import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "A class declared in a block-bodied arrow function in the template warns, since the template has the base depth of the instance script",
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
