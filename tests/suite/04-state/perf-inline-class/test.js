import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.inline-class"],
	description: "new with a class expression at the top level of the instance script warns perf_avoid_inline_class",
	kind: 'compile-warning',
	warnings: ['perf_avoid_inline_class']
});
