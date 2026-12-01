// The Remix plugin in headless Chromium, inside Remix's plugin engine (test/remix-host).
import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";
import { chromium, type Browser, type FrameLocator, type Page } from "playwright-core";
import { createServer, type ViteDevServer } from "vite";
import { afterAll, beforeAll, describe, expect, it } from "vitest";
import { compileStandard, type Soljson, type Source } from "../src/solc";

const root = fileURLToPath(new URL("..", import.meta.url));
const chrome = process.env.CHROME ?? "/usr/bin/chromium";
const ready = existsSync(`${root}/public/hevm.wasm`) && existsSync(chrome);
const solc = createRequire(import.meta.url)("solc/soljson.js") as Soljson;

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

contract CounterTest {
    bool public IS_TEST = true;
    Counter c;

    function setUp() public {
        c = new Counter();
    }

    function prove_bounded(uint256 x) public {
        c.add(x);
        assert(c.count() != 12345);
    }

    function check_other(uint256 x) public pure {
        assert(x != 7);
    }
}
`,
};

const noTests: Source = {
  path: "contracts/Plain.sol",
  content: "// SPDX-License-Identifier: MIT\npragma solidity ^0.8.0;\ncontract Plain { function f() public {} }\n",
};

// 2^64 paths: it runs until stopped
const slow: Source = {
  path: "contracts/Slow.sol",
  content: `// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

contract SlowTest {
    bool public IS_TEST = true;

    function prove_slow(uint256 x) public pure {
        uint256 s;
        for (uint256 i = 0; i < 64; i++) {
            if ((x >> i) & 1 == 1) s += i * i;
        }
        assert(s != 1);
    }
}
`,
};

type Call = [string, string, ...unknown[]];

describe.skipIf(!ready)("Remix plugin in Chromium", () => {
  let server: ViteDevServer;
  let browser: Browser;
  let page: Page;
  let plugin: FrameLocator;

  beforeAll(async () => {
    server = await createServer({ root, server: { port: 0, host: "127.0.0.1" }, logLevel: "silent" });
    await server.listen();
    browser = await chromium.launch({ executablePath: chrome, args: ["--no-sandbox"] });
    page = await browser.newPage();
    await page.goto(new URL("test/remix-host/index.html", server.resolvedUrls!.local[0]!).href);
    await page.evaluate(() => (window as unknown as { host: { ready: Promise<unknown> } }).host.ready);
    plugin = page.frameLocator("#plugin-hevm");
  }, 120_000);

  afterAll(async () => {
    await browser?.close();
    await server?.close();
  });

  async function compile(target: string, sources: Source[]) {
    const data = compileStandard(solc, sources);
    const input = JSON.stringify({ language: "Solidity", sources: Object.fromEntries(sources.map((s) => [s.path, { content: s.content }])) });
    await page.evaluate(([target, input, data]) => {
      const host = (window as unknown as { host: { compiled: (...a: unknown[]) => void } }).host;
      host.compiled(target, JSON.parse(input).sources, JSON.parse(data), input);
    }, [target, input, JSON.stringify(data)] as const);
  }

  const calls = () => page.evaluate(() => (window as unknown as { host: { calls: Call[] } }).host.calls.splice(0));

  async function setPrefix(prefix: string) {
    await plugin.locator("#prefix").fill(prefix);
  }

  const stateLabel = () => plugin.locator("#state .label").textContent();

  async function run() {
    await plugin.locator("#run").click();
    await expect.poll(() => plugin.locator("#stop").isDisabled(), { timeout: 300_000 }).toBe(true);
  }

  it("shows the functions it will check, and the counterexample where it fails", async () => {
    expect(await stateLabel()).toBe("Idle");
    expect(await plugin.locator("#stop").isDisabled()).toBe(true);
    await compile("contracts/Counter.sol", [counter]);
    await expect.poll(() => plugin.locator("#selection").textContent()).toContain("Checks 1 function:CounterTest: prove_bounded");
    await calls();
    await run();
    const card = plugin.locator(".test.fail");
    expect(await card.textContent()).toContain("prove_bounded(12345)");
    expect(await card.textContent()).toContain("Panic(0x01): assertion failed");
    expect(await plugin.locator("#status").textContent()).toMatch(/^0 passed, 1 failed in /);
    const made = await calls();
    const annotation = made.find(([p, m]) => p === "editor" && m === "addAnnotation");
    expect(annotation?.slice(2)).toEqual([
      { row: 21, column: 8, text: expect.stringContaining("prove_bounded fails for prove_bounded(12345)") as unknown, type: "error" },
      "contracts/Counter.sol",
    ]);
    expect(made.filter(([p]) => p === "terminal").map((c) => c[2])).toEqual([
      "Running hevm on contracts/Counter.sol...",
      { type: "error", value: expect.stringMatching(/^hevm on contracts\/Counter.sol: 0 passed, 1 failed in \S+$/) as unknown },
      "hevm done",
    ]);

    await card.locator("a").click();
    await expect.poll(async () => (await calls()).find(([p, m]) => p === "editor" && m === "highlight")?.slice(2)).toEqual([
      { start: { line: 21, column: 8 }, end: { line: 21, column: 34 } },
      "contracts/Counter.sol",
      "",
      { focus: true },
    ]);
  }, 300_000);

  it("checks every function for an empty prefix, and clears its old annotations", async () => {
    await setPrefix("");
    expect(await plugin.locator("#selection").textContent()).toContain("CounterTest: check_other, prove_bounded");
    await run();
    expect(await plugin.locator(".test.fail").count()).toBe(2);
    expect(await plugin.locator(".test.fail", { hasText: "check_other" }).textContent()).toContain("check_other(7)");
    expect((await calls()).filter(([p, m]) => p === "editor" && m === "clearAnnotations")).toEqual([
      ["editor", "clearAnnotations", "contracts/Counter.sol"],
    ]);
  }, 300_000);

  it("says how to write a test when there is none", async () => {
    await compile("contracts/Plain.sol", [noTests]);
    await expect.poll(() => plugin.locator("#selection").textContent()).toContain("bool public IS_TEST = true;");
    expect(await plugin.locator("#run").isDisabled()).toBe(true);
    await compile("contracts/Counter.sol", [counter]);
    await setPrefix("nope_");
    expect(await plugin.locator("#selection").textContent()).toBe('No function in CounterTest starts with "nope_".');
    expect(await plugin.locator("#run").isDisabled()).toBe(true);
  });

  it("passes changed settings to hevm, refuses bad ones, and shows statistics", async () => {
    await compile("contracts/Counter.sol", [counter]);
    await setPrefix("prove_");
    await plugin.locator("#settings summary").click();
    const loop = plugin.locator(".setting", { hasText: "Loop limit" }).locator("input");
    await loop.fill("x");
    expect(await plugin.locator("#settings-changed").textContent()).toBe("(invalid)");
    await plugin.locator("#run").click();
    expect(await plugin.locator("#status").textContent()).toBe("Loop limit: a whole number, at least -1");
    await loop.fill("3");
    await plugin.locator(".setting", { hasText: "Find all counterexamples" }).locator("input").check();
    expect(await plugin.locator("#settings-changed").textContent()).toBe("(2 changed)");
    await run();
    expect(await plugin.locator("#output").textContent()).toContain(
      "$ hevm test --prefix '' --match '^(prove_bounded)$' --max-iterations 3 --no-early-abort\n",
    );
    const stats = plugin.locator("#stats");
    expect(await stats.locator("h2").textContent()).toBe("Statistics");
    expect(await stats.locator(".counters").textContent()).toContain("Functions1 / 1");
    const row = stats.locator("tr", { hasText: "prove_bounded" });
    expect(await row.locator("td").last().textContent()).toBe("1");
    expect(Number(await stats.locator("tr", { hasText: "prove_bounded" }).locator("td").nth(3).textContent())).toBeGreaterThan(0);
    await plugin.locator("#settings-reset").click();
    expect(await plugin.locator("#settings-changed").textContent()).toBe("");
    expect(await loop.inputValue()).toBe("5");
  }, 300_000);

  it("stops a run, and runs again after", async () => {
    await compile("contracts/Slow.sol", [slow]);
    await setPrefix("prove_");
    await plugin.locator("#run").click();
    await expect.poll(() => plugin.locator("#status").textContent(), { timeout: 60_000 }).toMatch(/^prove_slow · 0 of 1/);
    expect(await stateLabel()).toBe("Running");
    expect(await plugin.locator("#run").isDisabled()).toBe(true);
    await calls();
    await plugin.locator("#stop").click();
    expect(await stateLabel()).toBe("Stopped");
    await expect.poll(async () => (await calls()).filter(([p]) => p === "terminal").map((c) => c[2])).toEqual(["Stopped."]);
    expect(await plugin.locator("#stop").isDisabled()).toBe(true);
    expect(await plugin.locator("#run").isEnabled()).toBe(true);
    await compile("contracts/Counter.sol", [counter]);
    await run();
    expect(await plugin.locator("#status").textContent()).toMatch(/^0 passed, 1 failed in /);
    expect(await stateLabel()).toBe("Finished");
  }, 300_000);

  it("clears the annotations of every source before a run, also those an earlier page made", async () => {
    await setPrefix("prove_");
    await compile("contracts/Counter.sol", [counter, noTests]);
    await calls();
    await run();
    const made = await calls();
    expect(made.filter(([p, m]) => p === "editor" && m === "clearAnnotations").map((c) => c[2]).sort()).toEqual([
      "contracts/Counter.sol",
      "contracts/Plain.sol",
    ]);
    expect(made.filter(([p, m]) => p === "editor" && m === "addAnnotation")).toHaveLength(1);
  }, 300_000);

  it("logs a pass in the terminal's normal colour", async () => {
    await setPrefix("prove_");
    await compile("contracts/Counter.sol", [{ ...counter, content: counter.content.replace("assert(c.count() != 12345);", "assert(c.count() == x);") }]);
    await calls();
    await run();
    const lines = (await calls()).filter(([p]) => p === "terminal").map((c) => c[2]);
    expect(lines).toEqual(["Running hevm on contracts/Counter.sol...", expect.stringMatching(/: 1 passed, 0 failed in /) as unknown, "hevm done"]);
  }, 300_000);
});
