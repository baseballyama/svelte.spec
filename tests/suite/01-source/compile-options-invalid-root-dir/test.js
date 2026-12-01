import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-string rootDir",
	kind: 'compile-error',
	compileOptions: {"rootDir":1},
	error: { code: "options_invalid_value" }
});
