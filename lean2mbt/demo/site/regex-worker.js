// Runs the engine, so that the page can stop it when it takes too long.

const response = await fetch("regex.wasm");
if (!response.ok) throw new Error(`regex.wasm: ${response.status}`);
const bytes = await response.arrayBuffer();
// The runtime logs a message if Lean code panics.
const { instance } = await WebAssembly.instantiate(bytes, { console }, {
  builtins: ["js-string"],
  importedStringConstants: "_",
});
instance.exports._start?.();

/** Searches with one of the two engines of lean-regex. */
function search(pattern, text, backtrack) {
  const start = performance.now();
  try {
    const result = instance.exports.search(pattern, text, backtrack ? 1 : 0);
    return { result, time: performance.now() - start };
  } catch (e) {
    // The stack was smaller than expected. The module can not be used any more.
    return { broken: String(e) };
  }
}

onmessage = ({ data: { id, pattern, text } }) => {
  const first = search(pattern, text, false);
  postMessage({ id, ...first });
  if (first.broken || JSON.parse(first.result).error) return;
  const second = search(pattern, text, true);
  postMessage({ id, second: true, agrees: second.result === first.result, ...second, result: undefined });
};
postMessage({ ready: bytes.byteLength });
