import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-function cssHash",
	kind: 'compile-error',
	compileOptions: {"cssHash":"x"},
	error: { code: "options_invalid_value" }
});
