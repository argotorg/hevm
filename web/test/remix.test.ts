// The Remix plugin's side: choosing functions in solc's output, and hevm on what it lays out.
import { existsSync, readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { beforeAll, describe, expect, it } from "vitest";
import { runHevm } from "../src/hevm";
import { parseTestOutput } from "../src/results";
import { compileStandard, forgeOut, type Soljson, type Source } from "../src/solc";
import { selectArgs, testContracts } from "../src/remix/tests";
import { defaults, invalid, restore, settings, settingsArgs } from "../src/remix/settings";

const wasmPath = fileURLToPath(new URL("../../dist-wasm/hevm.wasm", import.meta.url));
const solc = createRequire(import.meta.url)("solc/soljson.js") as Soljson;
let module: WebAssembly.Module;

beforeAll(async () => {
  if (!existsSync(wasmPath)) throw new Error(`${wasmPath} is missing: run wasm/build.sh first`);
  module = await WebAssembly.compile(readFileSync(wasmPath));
});

const counter: Source = {
  path: "contracts/Counter.sol",
  content: `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract Counter {
    uint256 public count;

    function add(uint256 x) public {
        count += x;
    }
}
`,
};

// no forge-std: the IS_TEST getter alone makes it a test
const counterTest: Source = {
  path: "tests/Counter.sol",
  content: `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

import "../contracts/Counter.sol";

contract CounterTest {
    bool public IS_TEST = true;
    Counter c;

    function setUp() public {
        c = new Counter();
    }

    function prove_small(uint8 x) public {
        c.add(x);
        assert(c.count() < 256);
    }

    function prove_bounded(uint256 x) public {
        c.add(x);
        assert(c.count() != 12345);
    }

    function check_other(uint256 x) public pure {
        assert(x != 7);
    }

    function invariant_never() public pure {
        assert(false);
    }
}
`,
};

const sources = [counter, counterTest];
const output = compileStandard(solc, sources);

async function hevmTest(prefix: string, extra: string[] = []) {
  const args = ["test", "--root", "/", ...selectArgs(testContracts(output, prefix)), ...extra];
  const run = await runHevm(module, args, { files: forgeOut(output, sources).files });
  return Object.fromEntries(parseTestOutput(run.stdout).map((t) => [t.name.split("(")[0], t]));
}

describe("choosing the functions to check", () => {
  it("takes contracts with IS_TEST, and the functions with the prefix", () => {
    expect(output.errors?.filter((e) => e.severity === "error") ?? []).toEqual([]);
    expect(testContracts(output, "prove_")).toEqual([
      { file: "tests/Counter.sol", contract: "CounterTest", functions: ["prove_bounded", "prove_small"] },
    ]);
  });

  it("takes every function for an empty prefix, but never setUp, IS_TEST or invariants", () => {
    expect(testContracts(output, "")[0]!.functions.sort()).toEqual(["check_other", "prove_bounded", "prove_small"]);
  });

  it("matches the names exactly", () => {
    expect(selectArgs([{ file: "a", contract: "A", functions: ["f", "g$1"] }])).toEqual(["--prefix", "", "--match", "^(f|g\\$1)$"]);
  });
});

describe("hevm test on the plugin's selection", () => {
  it("checks the prove_ functions only, and shows where they fail", async () => {
    const res = await hevmTest("prove_");
    expect(Object.keys(res).sort()).toEqual(["prove_bounded", "prove_small"]);
    expect(res.prove_small!.status).toBe("pass");
    expect(res.prove_bounded!.status).toBe("fail");
    expect(res.prove_bounded!.counterexamples[0]).toMatchObject({
      calldata: "prove_bounded(12345)",
      at: { file: "tests/Counter.sol", line: 21, code: "assert(c.count() != 12345)" },
    });
  });

  it("checks other prefixes, and all functions for an empty one", async () => {
    expect(Object.keys(await hevmTest("check_"))).toEqual(["check_other"]);
    const all = await hevmTest("");
    expect(Object.keys(all).sort()).toEqual(["check_other", "prove_bounded", "prove_small"]);
    expect(all.check_other!.counterexamples[0]!.calldata).toBe("check_other(7)");
  });

  it("keeps contracts apart whose files share a name", async () => {
    const other: Source = {
      path: "other/Counter.sol",
      content: "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.0;\ncontract Counter { function f() public {} }\n",
    };
    const all = [...sources, other];
    const files = forgeOut(compileStandard(solc, all), all).files;
    expect(Object.keys(files).filter((f) => f.endsWith(".json")).sort()).toEqual([
      "out/contracts/Counter.sol/Counter.json",
      "out/other/Counter.sol/Counter.json",
      "out/tests/Counter.sol/CounterTest.json",
    ]);
  });
});

const changed = {
  smtTimeout: "60",
  branchTimeout: "5",
  maxIterations: "3",
  askSmtIterations: "2",
  loopHeuristic: "Naive",
  maxDepth: "50",
  maxDynSize: "16",
  maxWidth: "50",
  noEarlyAbort: true,
  promiseNoReent: true,
  noAbstractArith: true,
};

describe("settings", () => {
  it("passes nothing for hevm's defaults", () => {
    expect(settingsArgs(defaults())).toEqual([]);
    expect(settings.every((s) => invalid(s, s.def) === undefined)).toBe(true);
  });

  it("passes what changed", () => {
    expect(settingsArgs({ ...defaults(), maxIterations: " -1 ", noEarlyAbort: true })).toEqual(["--max-iterations", "-1", "--no-early-abort"]);
    expect(Object.keys(changed).sort()).toEqual(settings.map((s) => s.key).sort());
  });

  it("finds bad values", () => {
    const loop = settings.find((s) => s.key === "maxIterations")!;
    expect(invalid(loop, "-2")).toBe("Loop limit: a whole number, at least -1");
    expect(invalid(loop, "2.5")).toBeDefined();
    expect(invalid(loop, "")).toBeDefined();
    expect(invalid(settings.find((s) => s.key === "maxDepth")!, "")).toBeUndefined();
  });

  it("restores saved values, keeping only known keys of the right type", () => {
    expect(restore({ maxIterations: "7", noEarlyAbort: "yes", other: 1 })).toEqual({ ...defaults(), maxIterations: "7" });
    expect(restore(null)).toEqual(defaults());
  });

  it("are all flags hevm.wasm accepts", async () => {
    const res = await hevmTest("prove_", settingsArgs({ ...defaults(), ...changed }));
    expect(res.prove_bounded!.status).toBe("fail");
    expect(res.prove_small!.status).toBe("pass");
  });
});
