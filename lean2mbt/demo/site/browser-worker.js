// Runs the regex engine of the browser, for comparison. It can take forever.

onmessage = ({ data: { id, pattern, text } }) => {
  let own;
  try {
    own = new RegExp(pattern, "gu");
  } catch {
    // Not every pattern of lean-regex is one in JavaScript.
    postMessage({ id });
    return;
  }
  const start = performance.now();
  const spans = [...text.matchAll(own)].map(m => [m.index, m.index + m[0].length]);
  postMessage({ id, spans, time: performance.now() - start });
};
