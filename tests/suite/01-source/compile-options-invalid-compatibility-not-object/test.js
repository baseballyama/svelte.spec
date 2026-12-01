import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a compatibility value that is not an object",
	kind: 'compile-error',
	compileOptions: {"compatibility":4},
	error: { code: "options_invalid_value" }
});
