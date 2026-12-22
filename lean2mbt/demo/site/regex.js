// The page of the regex tester. The engine runs in regex-worker.js.

const $ = id => document.getElementById(id);
const limit = 3000;
const shownMatches = 5000;
const shownRows = 100;

const tries = {
  dates: [String.raw`(\d{4})-(\d{2})-(\d{2})`, "Lean 4 was first released on 2021-01-04.\nIts first stable version, 4.0.0, followed on 2023-09-08."],
  words: [String.raw`[α-ω]+|\w+😀|[一-龯]+`, "Die Buchstaben αλφα und βητα, ein smile😀 und 日本語"],
  fold: ["(?i)straße|σας", "STRASSE, Straße, straße, STRAẞE, ΣΑΣ, σας"],
  sets: ["[a-z&&[^aeiou]]+", "consonants without any vowels"],
  explosive: ["(a*)*b", "a".repeat(2000)],
  invalid: ["(a|b", "ab"],
};

let worker;
let ready = false;
let timer;
/** The number of the latest search. Older answers are ignored. */
let current = 0;
/** Whether the latest search still has to be sent to the worker. */
let waiting = false;
/** Whether the first engine has not answered yet. */
let searching = false;

function startWorker() {
  ready = false;
  worker = new Worker("regex-worker.js", { type: "module" });
  worker.onmessage = receive;
  worker.onerror = e => {
    console.error(e.message);
    clearTimeout(timer);
    $("unsupported").hidden = false;
    $("unsupported").textContent = "The engine could not be started. It needs a browser with WebAssembly GC and JavaScript string builtins, such as a current Chrome, Edge or Firefox.";
    for (const c of document.querySelectorAll("main input, main textarea, main button")) c.disabled = true;
  };
}

function restart() {
  clearTimeout(timer);
  timer = undefined;
  worker.terminate();
  startWorker();
}

function send() {
  waiting = false;
  worker.postMessage({ id: current, pattern: $("pattern").value, text: $("text").value });
  timer = setTimeout(() => {
    restart();
    if (searching) finish(`Stopped after ${limit / 1000} seconds. The search was not finished.`, true);
    else $("second").textContent = `The second engine was stopped after ${limit / 1000} seconds.`;
  }, limit);
}

function search() {
  current++;
  searching = true;
  $("second").textContent = "";
  $("browser").textContent = "";
  if (other) stopComparing();
  // The worker answers one search after the other, so an old one would hold up this one.
  if (timer) restart();
  if (ready) send();
  else waiting = true;
}

function finish(message, isError) {
  searching = false;
  $("status").classList.toggle("error", isError);
  $("status").textContent = message;
  if (isError) {
    $("marked").replaceChildren();
    $("table").hidden = true;
  }
}

/** The worker for the browser's own engine, while it is running. */
let other;

/** Searches with the browser's own engine as well. */
function compare(matches) {
  if (!matches) return;
  const say = message => {
    clearTimeout(timeout);
    other.terminate();
    other = undefined;
    $("browser").textContent = message;
  };
  const timeout = setTimeout(() => say(`Your browser’s own engine did not finish in ${limit / 1000} seconds and was stopped.`), limit);
  stopComparing = () => say("");
  other = new Worker("browser-worker.js");
  other.onerror = () => say("");
  other.onmessage = ({ data }) => {
    if (!data.spans) return say("Your browser’s own engine can not read this pattern.");
    const same = data.spans.length === matches.length &&
      data.spans.every(([start, end], i) => start === matches[i][0][0] && end === matches[i][0][1]);
    say(same ? `Your browser’s own engine found the same in ${duration(data.time)}.`
      : "Your browser’s own engine finds something else here, because its rules differ, for example for \\w and \\b.");
  };
  other.postMessage({ id: current, pattern: $("pattern").value, text: $("text").value });
}
let stopComparing;

const duration = ms => (ms < 0.1 ? "less than 0.1 ms" : `${ms.toFixed(ms < 10 ? 1 : 0)} ms`);

function receive({ data }) {
  if (data.ready) {
    ready = true;
    $("bytes").textContent = `${Math.round(data.ready / 1000)} KB`;
    if (waiting) send();
    return;
  }
  if (data.id !== current) return;
  if (!data.second && !data.broken) compare(JSON.parse(data.result).matches);
  if (data.broken) {
    restart();
    if (searching) finish("This needs more stack than the browser gives.", true);
    else $("second").textContent = "The second engine needs more stack than the browser gives.";
    return;
  }
  if (data.second) {
    clearTimeout(timer);
    timer = undefined;
    $("second").textContent = data.agrees
      ? `lean-regex has a second engine, which works by backtracking. It found the same in ${duration(data.time)}.`
      : "The second engine of lean-regex does not find the same! Please report it.";
    return;
  }
  const { matches, error, by } = JSON.parse(data.result);
  if (error) {
    clearTimeout(timer);
    timer = undefined;
    const reason = { pattern: "This is not a valid pattern", types: "The engine refused this", depth: "The engine stopped before the stack was full" }[by];
    // Some messages have a hint on a second line.
    const [message, hint] = error.split(/\s*\n\s*hint: /);
    finish(`${reason}: ${message}.${hint ? ` Hint: ${hint.replace(/\.?$/, ".")}` : ""}`, true);
    return;
  }
  const count = matches.length === 0 ? "No match" : matches.length === 1 ? "1 match" : `${matches.length.toLocaleString("en")} matches`;
  const more = matches.length > shownMatches ? ` The first ${shownMatches.toLocaleString("en")} are marked.` : "";
  finish(`${count}, found in ${duration(data.time)}.${more}`, false);
  show(matches);
}

function show(matches) {
  const text = $("text").value;
  const parts = [];
  let at = 0;
  for (const [[start, end]] of matches.slice(0, shownMatches)) {
    parts.push(text.slice(at, start));
    const mark = document.createElement("mark");
    mark.textContent = text.slice(start, end);
    parts.push(mark);
    at = end;
  }
  parts.push(text.slice(at));
  $("marked").replaceChildren(...parts);

  $("table").hidden = matches.length === 0;
  if (matches.length === 0) return;
  const row = (tag, cells) => {
    const tr = document.createElement("tr");
    for (const c of cells) {
      const e = document.createElement(tag);
      if (tag === "th") e.scope = "col";
      if (c === null) {
        e.textContent = "not used";
        e.className = "empty";
      } else e.textContent = c;
      tr.append(e);
    }
    return tr;
  };
  const [head, body] = [$("groups").tHead, $("groups").tBodies[0]];
  head.replaceChildren(row("th", ["Position", "Match", ...matches[0].slice(1).map((_, i) => `Group ${i + 1}`)]));
  body.replaceChildren(...matches.slice(0, shownRows).map(groups =>
    row("td", [`${groups[0][0]}–${groups[0][1]}`, ...groups.map(g => g && text.slice(...g))])));
  if (matches.length > shownRows) {
    const cell = body.insertRow().insertCell();
    cell.colSpan = matches[0].length + 1;
    cell.className = "empty";
    cell.textContent = `and ${(matches.length - shownRows).toLocaleString("en")} more`;
  }
}

$("tester").addEventListener("submit", e => e.preventDefault());
$("pattern").addEventListener("input", search);
$("text").addEventListener("input", search);
for (const b of document.querySelectorAll("[data-try]")) {
  b.addEventListener("click", () => {
    [$("pattern").value, $("text").value] = tries[b.dataset.try];
    search();
  });
}
startWorker();
search();
