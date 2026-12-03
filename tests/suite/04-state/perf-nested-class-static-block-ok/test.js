import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.perf.nested-class'],
	description:
		'Near miss: in a Svelte module, a class declared in a static block of a top-level class (depth 1) does not cause perf_avoid_nested_class',
	kind: 'compile',
	warnings: []
});
