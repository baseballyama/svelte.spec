import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.perf.nested-class'],
	description: 'A class declaration in a reactive statement warns perf_avoid_nested_class, once',
	compileOptions: { runes: false },
	kind: 'compile-warning',
	warnings: ['perf_avoid_nested_class']
});
