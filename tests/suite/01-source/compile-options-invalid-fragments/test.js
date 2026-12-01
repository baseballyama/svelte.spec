import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for an unknown fragments value",
	kind: 'compile-error',
	compileOptions: {"fragments":"dom"},
	error: { code: "options_invalid_value" }
});
