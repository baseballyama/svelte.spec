import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.css-injected"],
	description: "The css: \"injected\" compile option is accepted for a component that uses a custom renderer",
	kind: 'compile',
	compileOptions: { css: 'injected', experimental: { customRenderer: true } },
	warnings: []
});
