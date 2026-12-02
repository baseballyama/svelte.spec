import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.perf.nested-class"],
	description: "perf_avoid_nested_class applies to legacy-mode components too",
	kind: 'compile-warning',
	warnings: ["perf_avoid_nested_class"]
});
