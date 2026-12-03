import { defineTest } from '#harness';

export default defineTest({
	spec: ["options.ce.object-shape"],
	description: "A string literal key in the customElement object",
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: "svelte_options_invalid_customelement" }
});
