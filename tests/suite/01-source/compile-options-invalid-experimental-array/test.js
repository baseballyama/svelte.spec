import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for an experimental value that is an array",
	kind: 'compile-error',
	compileOptions: {"experimental":[]},
	error: { code: "options_invalid_value" }
});
