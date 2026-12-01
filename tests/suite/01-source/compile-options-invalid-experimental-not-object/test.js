import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for an experimental value that is not an object",
	kind: 'compile-error',
	compileOptions: {"experimental":1},
	error: { code: "options_invalid_value" }
});
