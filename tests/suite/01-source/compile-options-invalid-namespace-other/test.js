import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for an unknown namespace",
	kind: 'compile-error',
	compileOptions: {"namespace":"foreign"},
	error: { code: "options_invalid_value" }
});
