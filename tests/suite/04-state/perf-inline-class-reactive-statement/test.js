import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.perf.inline-class'],
	description: 'An instantiated class expression in a reactive statement warns perf_avoid_inline_class, once',
	compileOptions: { runes: false },
	kind: 'compile-warning',
	warnings: ['perf_avoid_inline_class']
});
