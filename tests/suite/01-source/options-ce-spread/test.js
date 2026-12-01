import { defineTest } from '#harness';

export default defineTest({
spec: ["options.ce.object-shape"],
	description: "An object literal with a spread element",
	kind: 'compile-error',
	compileOptions: {"customElement":true},
	error: { code: "svelte_options_invalid_customelement" }
});
