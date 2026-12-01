import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-string outputFilename",
	kind: 'compile-error',
	compileOptions: {"outputFilename":1},
	error: { code: "options_invalid_value" }
});
