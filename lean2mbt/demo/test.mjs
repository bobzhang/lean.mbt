// Tests the module of a built page: node test.mjs DIR
// The expected results are computed here, without the translated code.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { join } from "node:path";

const bytes = readFileSync(join(process.argv[2], "demo.wasm"));
const { instance } = await WebAssembly.instantiate(bytes, {}, { builtins: ["js-string"], importedStringConstants: "_" });
instance.exports._start?.();
const call = (name, ...args) => JSON.parse(instance.exports[name](...args));

let seed = 7;
const random = n => (seed = (seed * 48271) % 2147483647) % n;
const big = () => BigInt(random(1000)) ** BigInt(random(9) + 1);

for (let round = 0; round < 300; round++) {
  const xs = Array.from({ length: random(60) }, big);
  const sorted = xs.toSorted((a, b) => (a < b ? -1 : a > b ? 1 : 0)).map(String);
  assert.deepEqual(call("sort", xs.join(round % 2 ? ", " : "\n")).output, sorted);

  const entries = Array.from({ length: random(120) }, (_, i) => [random(80), `value ${i}`]);
  const text = entries.map(e => e.join(" ")).join("\n");
  const map = new Map(entries);
  const r = call("tree", text);
  const keys = [];
  /** The depth and the number of black nodes on every path. */
  const visit = t => {
    if (!t) return [0, 0];
    const [d1, b1] = visit(t.left);
    keys.push(Number(t.key));
    assert.equal(t.value, map.get(Number(t.key)));
    const [d2, b2] = visit(t.right);
    assert.equal(b1, b2);
    assert(!(t.red && (t.left?.red || t.right?.red)));
    return [Math.max(d1, d2) + 1, b1 + (t.red ? 0 : 1)];
  };
  const [depth] = visit(r.tree);
  assert.deepEqual(keys, [...map.keys()].sort((a, b) => a - b));
  assert.equal(r.size, String(map.size));
  assert.equal(r.depth, String(depth));
  assert(depth <= 2 * Math.floor(Math.log2(map.size + 1)));
  for (let key = 0; key < 80; key += 7) assert.equal(call("find", text, String(key)).value, map.get(key) ?? null);

  const expression = level => {
    if (level === 0 || random(5) === 0) return String(big());
    const [a, b] = [expression(level - 1), expression(level - 1)];
    return random(2) ? `(${a} ${"+-*"[random(3)]} ${b})` : `${a}${"+-*"[random(3)]}${b}`;
  };
  const e = expression(4);
  const value = String(eval(e.replace(/\d+/g, "$&n")));
  const c = call("calculate", e);
  assert.deepEqual([c.value, c.result, c.steps.at(-1)], [value, value, [value]], e);
  // The instructions that are shown have to give the stacks that are shown.
  const stack = [];
  const stacks = c.code.map(instruction => {
    const [name, n] = instruction.split(" ");
    if (name === "push") stack.push(BigInt(n));
    else {
      const [b, a] = [stack.pop(), stack.pop()];
      stack.push({ add: a + b, sub: a - b, mul: a * b }[name]);
    }
    return stack.map(String).reverse();
  });
  assert.deepEqual(c.steps, stacks);
}

const refused = (by, name, ...args) => assert.equal(call(name, ...args).by, by, `${name} ${args}`.slice(0, 60));
refused("types", "sort", "3 -1");
refused("types", "find", "1 a", "-1");
refused("page", "sort", "3 x");
assert.equal(call("sort", "3 x").error, "“x” is not a whole number");
for (const e of ["", "2 * (3", "1 +", "1)", "a"]) refused("page", "calculate", e);
for (let i = 0; i < 3; i++) {
  refused("depth", "sort", Array.from({ length: 3000 }, (_, i) => i).join(" "));
  refused("depth", "calculate", "(".repeat(3000) + "1" + ")".repeat(3000));
}
assert.deepEqual(call("sort", "2 1").output, ["1", "2"]);
console.log("ok   the module of the page");
