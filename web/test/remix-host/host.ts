// Remix's plugin engine with stand-ins for the plugins the hevm plugin talks to: the
// test emits compilations through window.host and reads what reached the editor and terminal.
import { Engine, Plugin, PluginManager } from "@remixproject/engine";
import { IframePlugin } from "@remixproject/engine-web";

type Call = [plugin: string, method: string, ...args: unknown[]];
const calls: Call[] = [];

class SidePanel extends Plugin {
  constructor() {
    super({ name: "sidePanel", methods: ["addView", "removeView", "focus"] });
  }
  addView(_profile: unknown, view: HTMLElement) {
    view.style.width = "400px";
    view.style.height = "800px";
    document.getElementById("side-panel")!.append(view);
  }
  removeView() {}
  focus() {}
}

class Recorder extends Plugin {
  constructor(name: string, methods: string[]) {
    super({ name, methods });
    for (const m of methods) (this as unknown as Record<string, unknown>)[m] = (...args: unknown[]) => void calls.push([name, m, ...args]);
  }
}

class Solidity extends Plugin {
  last: unknown = null;
  constructor() {
    super({ name: "solidity", methods: ["getCompilationResult"], events: ["compilationFinished"] });
  }
  getCompilationResult() {
    return this.last;
  }
  compiled(target: string, sources: Record<string, { content: string }>, data: unknown, input: string) {
    const source = { sources, target };
    this.last = { data, source };
    this.emit("compilationFinished", target, source, "soljson", data, input, "0.8.39");
  }
}

class Theme extends Plugin {
  constructor() {
    super({ name: "theme", methods: ["currentTheme"], events: ["themeChanged"] });
  }
  currentTheme() {
    return { name: "Light", quality: "light" };
  }
}

const engine = new Engine();
const manager = new PluginManager();
const solidity = new Solidity();
const hevm = new IframePlugin({ name: "hevm", location: "sidePanel", url: new URL("../../remix/index.html", location.href).href });
engine.register([
  manager,
  new SidePanel(),
  solidity,
  new Theme(),
  new Recorder("editor", ["addAnnotation", "clearAnnotations", "highlight", "discardHighlight"]),
  new Recorder("terminal", ["log"]),
  hevm,
]);

const ready = manager.activatePlugin(["sidePanel", "solidity", "theme", "editor", "terminal", "hevm"]);

Object.assign(window, { host: { ready, calls, compiled: solidity.compiled.bind(solidity) } });
