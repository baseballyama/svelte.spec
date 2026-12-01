import { defineTest } from '#harness';

export default defineTest({
	spec: ["renderer.restrict.allowed"],
	description: "Legacy mode (without on:) is accepted",
	kind: 'compile',
	compileOptions: { experimental: { customRenderer: true } },
	warnings: []
});
