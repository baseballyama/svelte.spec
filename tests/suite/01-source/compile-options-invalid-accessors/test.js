import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-Boolean accessors. NOTE: the reference emits options_deprecated_accessors once per process, also for this failing compilation, so a later test in the same worker that asserts that warning depends on test order",
	kind: 'compile-error',
	compileOptions: {"accessors":"yes"},
	error: { code: "options_invalid_value" }
});
