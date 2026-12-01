import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for a non-Boolean discloseVersion",
	kind: 'compile-error',
	compileOptions: {"discloseVersion":0},
	error: { code: "options_invalid_value" }
});
