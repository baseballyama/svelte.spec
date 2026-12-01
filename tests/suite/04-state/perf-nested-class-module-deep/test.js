import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "In a Svelte module, a class declaration in a function nested in another function warns perf_avoid_nested_class",
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
