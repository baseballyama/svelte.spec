import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.compile.custom-renderer-value","renderer.select.function"],
	description: "A function may return a relative path",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: () => './renderer.js' } },
	warnings: []
});
