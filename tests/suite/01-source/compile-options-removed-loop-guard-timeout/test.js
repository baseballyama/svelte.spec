import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.removed-warning"],
	description: "loopGuardTimeout is ignored with a warning",
	kind: 'compile-warning',
	compileOptions: {"loopGuardTimeout":100},
	warnings: ["options_removed_loop_guard_timeout"]
});
