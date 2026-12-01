import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-string cssOutputFilename",
	kind: 'compile-error',
	compileOptions: {"cssOutputFilename":1},
	error: { code: "options_invalid_value" }
});
