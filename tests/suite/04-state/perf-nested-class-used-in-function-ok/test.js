import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class","state.perf.inline-class"],
	description: "A top-level class instantiated in a function warns neither perf_avoid_nested_class nor perf_avoid_inline_class (port of validator/inline-new-class-3)",
	kind: 'compile',
	warnings: []
});
