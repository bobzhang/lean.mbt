// The page around the translated functions. They take text and return JSON, see ../web/main.mbt.

const $ = id => document.getElementById(id);
const svg = (tag, attributes = {}, ...children) => {
  const e = document.createElementNS("http://www.w3.org/2000/svg", tag);
  for (const [k, v] of Object.entries(attributes)) e.setAttribute(k, v);
  e.append(...children);
  return e;
};

async function load() {
  const response = await fetch("demo.wasm");
  if (!response.ok) throw new Error(`demo.wasm: ${response.status}`);
  const bytes = await response.arrayBuffer();
  $("bytes").textContent = `${Math.round(bytes.byteLength / 1000)} KB`;
  const { instance } = await WebAssembly.instantiate(bytes, {}, {
    builtins: ["js-string"],
    importedStringConstants: "_",
  });
  instance.exports._start?.();
  return instance.exports;
}

let lean;
/** The result of a translated function, and how long it took. */
function call(name, ...args) {
  const start = performance.now();
  const text = lean[name](...args);
  const ms = performance.now() - start;
  return { ...JSON.parse(text), time: ms < 0.1 ? "less than 0.1 ms" : `${ms.toFixed(1)} ms` };
}

const reasons = {
  types: "The translated code refused this value, because the Lean type does not have it",
  depth: "The translated code stopped before the stack was full",
  page: "This can not be read",
};
/** Shows the outcome of a check that the page has made itself. */
function report(element, holds, text) {
  element.classList.toggle("error", !holds);
  element.textContent = holds ? text : `This contradicts the theorem! Please report it. ${text}`;
}
function complain(element, { error, by }) {
  element.classList.add("error");
  element.textContent = `${reasons[by]}: ${error}.`;
}

/* Sorting */

function bars(values) {
  const largest = values.reduce((a, b) => (a > b ? a : b), 1n);
  const e = svg("svg", { viewBox: `0 0 ${values.length} 100`, preserveAspectRatio: "none" });
  values.forEach((v, i) => {
    const height = Math.max(1, Number((v * 1000n) / largest) / 10);
    e.append(svg("rect", { x: i + 0.08, y: 100 - height, width: 0.84, height }));
  });
  return e;
}

function sort() {
  const r = call("sort", $("numbers").value);
  $("bars").replaceChildren();
  $("sorted").textContent = "";
  if (r.error) return complain($("sort-check"), r);
  const [input, output] = [r.input.map(BigInt), r.output.map(BigInt)];
  $("sorted").textContent = r.output.join(", ");
  if (input.length === 0) return report($("sort-check"), output.length === 0, "Nothing to sort.");
  $("bars").append(bars(input), bars(output));
  const counts = new Map();
  for (const x of input) counts.set(x, (counts.get(x) ?? 0) + 1);
  for (const x of output) counts.set(x, (counts.get(x) ?? 0) - 1);
  const holds = output.every((x, i) => i === 0 || output[i - 1] <= x) && [...counts.values()].every(n => n === 0);
  report($("sort-check"), holds, `Checked: ${output.length === 1 ? "1 number" : `all ${output.length} numbers`} in order, none lost. It took ${r.time}.`);
}

const random = n => Math.floor(Math.random() * n);
const sortInputs = {
  random: () => Array.from({ length: 300 }, () => random(1000)).join(", "),
  huge: () => Array.from({ length: 6 }, () => String(random(9) + 1) + Array.from({ length: 24 + random(4) }, () => random(10)).join("")).join(", "),
  negative: () => "3, 1, -2",
  many: () => Array.from({ length: 3000 }, () => random(10000)).join(", "),
};

/* The tree */

let entries = [];
const lines = () => entries.map(([k, v]) => `${k} ${v}`).join("\n");

function draw(tree, last) {
  const [stepX, stepY, r] = [34, 52, 15];
  const lineGroup = svg("g");
  const nodes = svg("g");
  let column = 0;
  let deepest = 0;
  const place = (t, level) => {
    if (!t) return null;
    deepest = Math.max(deepest, level);
    const left = place(t.left, level + 1);
    const x = column++ * stepX + r + 3;
    const y = level * stepY + r + 3;
    const right = place(t.right, level + 1);
    for (const c of [left, right]) if (c) lineGroup.append(svg("line", { x1: x, y1: y, x2: c.x, y2: c.y }));
    const label = t.key.length > 3 ? `${t.key.slice(0, 2)}…` : t.key;
    const title = svg("title");
    title.textContent = `${t.key}: ${t.value}`;
    const text = svg("text", { x, y });
    text.textContent = label;
    nodes.append(svg("g", { class: `${t.red ? "red" : ""} ${t.key === last ? "last" : ""}` }, title, svg("circle", { cx: x, cy: y, r }), text));
    return { x, y };
  };
  place(tree, 0);
  const [width, height] = [(column - 1) * stepX + 2 * r + 6, deepest * stepY + 2 * r + 6];
  return svg("svg", { width, height, viewBox: `0 0 ${width} ${height}` }, lineGroup, nodes);
}

/** Whether the tree has the shape that `Balanced` and `Ordered` describe, and its depth. */
function inspect(t, low, high) {
  if (!t) return { ok: true, black: 0, depth: 0 };
  const key = BigInt(t.key);
  const [l, r] = [inspect(t.left, low, key), inspect(t.right, key, high)];
  const ok = l.ok && r.ok && l.black === r.black && !(t.red && (t.left?.red || t.right?.red)) &&
    (low === null || low < key) && (high === null || key < high);
  return { ok, black: l.black + (t.red ? 0 : 1), depth: Math.max(l.depth, r.depth) + 1 };
}

function showTree(last) {
  $("found").textContent = "";
  const r = call("tree", lines());
  if (r.error) {
    complain($("tree-check"), r);
    return false;
  }
  if (!r.tree) {
    const p = document.createElement("p");
    p.className = "empty";
    p.textContent = "The tree is empty. Store a key to start.";
    $("drawing").replaceChildren(p);
    $("tree-check").textContent = "";
    return true;
  }
  const drawing = $("drawing");
  drawing.replaceChildren(draw(r.tree, last));
  drawing.scrollLeft = (drawing.scrollWidth - drawing.clientWidth) / 2;
  const [size, limit] = [Number(r.size), 2 * Math.floor(Math.log2(Number(r.size) + 1))];
  const seen = inspect(r.tree, null, null);
  const holds = seen.ok && seen.depth === Number(r.depth) && seen.depth <= limit && size === new Set(entries.map(e => BigInt(e[0]))).size;
  report($("tree-check"), holds, `Checked: ${size} ${size === 1 ? "key" : "keys"}, depth ${seen.depth}, and the theorem allows ${limit}. A tree without balancing could be ${size} deep.`);
  return true;
}

function store(more, last) {
  const before = entries;
  entries = [...entries, ...more].slice(-400);
  // A refused key must not stay in the list.
  if (!showTree(last)) entries = before;
}

function look() {
  const key = $("key").value.trim();
  const r = call("find", lines(), key);
  if (r.error) return complain($("found"), r);
  $("found").classList.remove("error");
  const expected = entries.findLast(e => BigInt(e[0]) === BigInt(key))?.[1] ?? null;
  if (r.value !== expected) return report($("found"), false, "");
  $("found").textContent = r.value === null ? `Checked: ${key} is not in the tree.` : `Checked: the value stored last for ${key} is “${r.value}”.`;
}

/* The compiler */

function calculate() {
  const r = call("calculate", $("expression").value);
  const body = $("steps").tBodies[0];
  body.replaceChildren();
  $("steps").hidden = Boolean(r.error);
  if (r.error) return complain($("calc-check"), r);
  // The value according to the page: it runs the instructions itself.
  const stack = [];
  r.code.forEach((instruction, i) => {
    const [name, n] = instruction.split(" ");
    if (name === "push") stack.push(BigInt(n));
    else {
      const [b, a] = [stack.pop(), stack.pop()];
      stack.push(name === "add" ? a + b : name === "sub" ? a - b : a * b);
    }
    const row = body.insertRow();
    row.insertCell().textContent = instruction;
    row.insertCell().textContent = r.steps[i].toReversed().join("  ");
  });
  const holds = r.result === r.value && stack.length === 1 && String(stack[0]) === r.value;
  report($("calc-check"), holds, `Checked: the expression and its compiled program both give ${r.value}.`);
}

const expressions = {
  big: "123456789012345678901234567890 * 987654321098765432109876543210 - 1",
  open: "2 * (3 + 4",
  deep: "(".repeat(3000) + "1" + ")".repeat(3000),
};

/* Events */

function start() {
  $("numbers").addEventListener("input", sort);
  $("sort").addEventListener("submit", e => e.preventDefault());
  $("calc").addEventListener("submit", e => e.preventDefault());
  $("expression").addEventListener("input", calculate);
  $("tree").addEventListener("submit", e => {
    e.preventDefault();
    const key = $("key").value.trim();
    store([[key, $("value").value]], key);
  });
  $("look").addEventListener("click", look);
  for (const b of document.querySelectorAll("[data-try]")) {
    b.addEventListener("click", () => {
      const what = b.dataset.try;
      if (what in sortInputs) {
        $("numbers").value = sortInputs[what]();
        sort();
      } else if (what in expressions) {
        $("expression").value = expressions[what];
        calculate();
      } else if (what === "clear") {
        entries = [];
        showTree();
      } else if (what === "ascending") {
        entries = [];
        store(Array.from({ length: 31 }, (_, i) => [String(i + 1), `number ${i + 1}`]));
      } else {
        store(Array.from({ length: 20 }, () => random(1000)).map(k => [String(k), `number ${k}`]));
      }
    });
  }
  sort();
  store([["50", "sun"], ["30", "mercury"], ["70", "venus"], ["20", "earth"], ["40", "mars"], ["60", "jupiter"], ["80", "saturn"], ["10", "uranus"]]);
  calculate();
}

try {
  lean = await load();
  start();
} catch (e) {
  console.error(e);
  $("unsupported").hidden = false;
  $("unsupported").textContent = "The programs could not be started. They need a browser with WebAssembly GC and JavaScript string builtins, such as a current Chrome, Edge or Firefox.";
  for (const c of document.querySelectorAll("main input, main textarea, main button")) c.disabled = true;
}
