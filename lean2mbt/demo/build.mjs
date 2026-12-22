// Builds the web page into the directory given as the argument:
//   node build.mjs DIR
// It compiles the modules, and copies the Lean code that the page shows from the files that were
// proved, so that the two can not differ.
import { execFileSync } from "node:child_process";
import { copyFileSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { dirname, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

const here = dirname(fileURLToPath(import.meta.url));
const root = resolve(here, "../..");
if (!process.argv[2]) throw new Error("usage: node build.mjs DIR");
const out = resolve(process.argv[2]);

/** A declaration, without its documentation; for `statement` without the proof. */
function declaration(file, part, name) {
  const lines = readFileSync(join(here, "..", file), "utf8").split("\n");
  const starts = lines.flatMap((l, i) => (/^(def|theorem) (\S+)/.exec(l)?.[2] === name ? [i] : []));
  if (starts.length !== 1) throw new Error(`${file} has ${starts.length} declarations called ${name}`);
  let end = starts[0];
  while (end < lines.length && lines[end] !== "") end++;
  const text = lines.slice(starts[0], end).join("\n");
  if (part === "whole") return text;
  const proof = text.indexOf(" :=");
  if (proof < 0) throw new Error(`${name} has no proof`);
  return text.slice(0, proof);
}
const escape = s => s.replace(/&/g, "&amp;").replace(/</g, "&lt;").replace(/>/g, "&gt;");

mkdirSync(out, { recursive: true });
const page = readFileSync(join(here, "site/index.html"), "utf8").replace(
  /<!-- lean (\S+) (statement|whole) (\S+) -->/g,
  (_, file, part, name) => escape(declaration(file, part, name)),
);
if (page.includes("<!-- lean")) throw new Error("a placeholder was not replaced");
writeFileSync(join(out, "index.html"), page);
for (const f of ["style.css", "app.js", "regex.html", "regex.js", "regex-worker.js", "browser-worker.js"]) copyFileSync(join(here, "site", f), join(out, f));

for (const [name, target] of [["web", "demo.wasm"], ["regexweb", "regex.wasm"]]) {
  execFileSync("moon", ["build", "--target", "wasm-gc", "--release", `lean2mbt/demo/${name}`], { cwd: root, stdio: "inherit" });
  copyFileSync(join(root, `_build/wasm-gc/release/build/lean2mbt/demo/${name}/${name}.wasm`), join(out, target));
}
