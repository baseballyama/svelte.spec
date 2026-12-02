import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.inline-class"],
	description: "new class in a template expression warns perf_avoid_inline_class",
	kind: 'compile-warning',
	warnings: ["perf_avoid_inline_class"]
});
