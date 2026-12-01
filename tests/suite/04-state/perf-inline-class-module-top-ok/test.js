import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.inline-class"],
	description: "Near miss: new with a class expression at the top level of a Svelte module, or in an arrow function with an expression body there, does not warn",
	kind: 'compile',
	warnings: []
});
