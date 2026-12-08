import { defineConfig } from "vitest/config";

export default defineConfig({
  base: "./",
  worker: { format: "es" },
  build: {
    rollupOptions: {
      input: { main: "index.html", remix: "remix/index.html" },
    },
  },
  test: {
    testTimeout: 600_000,
  },
});
