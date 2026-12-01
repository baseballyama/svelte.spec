import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "A class declaration in a function of the instance script warns perf_avoid_nested_class; one at the top level does not",
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
