import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "Near miss: in a Svelte module, a class declaration in a top-level function, and a class expression in a function, do not warn",
	kind: 'compile',
	warnings: []
});
