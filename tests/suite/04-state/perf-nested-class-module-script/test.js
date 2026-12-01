import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "In the module script of a component, a class declaration inside a function warns perf_avoid_nested_class",
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
