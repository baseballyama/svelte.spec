import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.perf.nested-class'],
	description:
		'A class static block counts for the function depth: in a Svelte module, a class declared in a static block of a class declared in a top-level function (depth 2) causes perf_avoid_nested_class',
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
