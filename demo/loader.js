// Minimal AMD loader for the tsc --outFile bundle: modules are defined in
// dependency order, instantiated on first use.
(function (g) {
  const defs = {}, cache = {};
  g.define = (id, deps, f) => { defs[id] = { deps, f }; };
  g.amdRequire = function req(id) {
    if (cache[id]) return cache[id];
    const d = defs[id], exports = {};
    cache[id] = exports;
    d.f(...d.deps.map((x) => (x === "require" ? req : x === "exports" ? exports : req(x))));
    return exports;
  };
})(globalThis);
