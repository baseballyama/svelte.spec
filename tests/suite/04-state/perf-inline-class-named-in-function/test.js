import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.inline-class"],
	description: "new with a named class expression inside a function of the instance script warns (port of validator/inline-new-class-4)",
	kind: 'compile-warning',
	warnings: ["perf_avoid_inline_class"]
});
