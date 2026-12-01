import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-function warningFilter",
	kind: 'compile-error',
	compileOptions: {"warningFilter":1},
	error: { code: "options_invalid_value" }
});
