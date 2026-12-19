// What the pages' inline scripts see: amdRequire (demo/loader.js) returns the
// exports of a generated module, typed from the generated TypeScript itself,
// so `demo/check` fails when a page calls what leanto no longer writes.
// The generated trees are where demo/build reads them (git-ignored).
declare function amdRequire(id: "Examples/Raft"): typeof import("../.lake/pagesgen/ts/Examples/Raft.ts");
declare function amdRequire(id: "Examples/Paxos"): typeof import("../.lake/pagesgen/ts/Examples/Paxos.ts");
declare function amdRequire(id: "Examples/ORSet"): typeof import("../.lake/pagesgen/ts/Examples/ORSet.ts");
declare function amdRequire(id: "Examples/FeatureFlags"): typeof import("../.lake/pagesgen/ts/Examples/FeatureFlags.ts");
declare function amdRequire(id: "Examples/Money"): typeof import("../.lake/pagesgen/ts/Examples/Money.ts");
declare function amdRequire(id: "Examples/Validators"): typeof import("../.lake/pagesgen/ts/Examples/Validators.ts");
declare function amdRequire(id: "Examples/Semver"): typeof import("../.lake/pagesgen/ts/Examples/Semver.ts");
declare function amdRequire(id: "Billing/Account"): typeof import("../apps/billing/gen/ts/Billing/Account.ts");
declare function amdRequire(id: "Billing/Sim"): typeof import("../apps/billing/gen/ts/Billing/Sim.ts");
declare function amdRequire(id: "Billing/Calendar"): typeof import("../apps/billing/gen/ts/Billing/Calendar.ts");
declare function amdRequire(id: "Billing/Money"): typeof import("../apps/billing/gen/ts/Billing/Money.ts");
declare function amdRequire(id: "Billing/Invoice"): typeof import("../apps/billing/gen/ts/Billing/Invoice.ts");

// The pages are plain scripts over the DOM: elements are looked up by id and
// trusted to exist, so those lookups are untyped. Calls into generated code
// stay fully checked.
interface Document {
  getElementById(id: string): any;
  querySelector(selector: string): any;
  querySelectorAll(selector: string): any;
}
