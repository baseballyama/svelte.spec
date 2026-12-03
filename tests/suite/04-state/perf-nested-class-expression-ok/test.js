import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.perf.nested-class'],
	description:
		'Near miss: a class expression that is not the callee of new, inside a function of the instance script (function depth 2, where a class declaration warns), does not cause perf_avoid_nested_class',
	kind: 'compile',
	warnings: []
});
