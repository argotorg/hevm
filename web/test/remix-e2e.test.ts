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

  async function run() {
    await plugin.locator("#run").click();
    await plugin.locator("#run").waitFor({ state: "visible", timeout: 300_000 });
  }

  it("shows the functions it will check, and the counterexample where it fails", async () => {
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
    expect(made.find(([p]) => p === "terminal")?.[2]).toMatchObject({ type: "error", value: expect.stringContaining("0 passed, 1 failed") as unknown });

    await card.locator("a").click();
    await expect.poll(async () => (await calls()).find(([p, m]) => p === "editor" && m === "highlight")?.slice(2)).toEqual([
      { start: { line: 21, column: 8 }, end: { line: 21, column: 34 } },
      "contracts/Counter.sol",
      "",
      { focus: true },
    ]);
  }, 300_000);

  it("checks every function for *, and clears its old annotations", async () => {
    await setPrefix("*");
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

  it("stops a run, and runs again after", async () => {
    await compile("contracts/Slow.sol", [slow]);
    await setPrefix("prove_");
    await plugin.locator("#run").click();
    await expect.poll(() => plugin.locator("#status").textContent(), { timeout: 60_000 }).toMatch(/^prove_slow · 0 of 1/);
    await plugin.locator("#stop").click();
    expect(await plugin.locator("#status").textContent()).toBe("Stopped");
    expect(await plugin.locator("#run").isVisible()).toBe(true);
    await compile("contracts/Counter.sol", [counter]);
    await run();
    expect(await plugin.locator("#status").textContent()).toMatch(/^0 passed, 1 failed in /);
  }, 300_000);
});
