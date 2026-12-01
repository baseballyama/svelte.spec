import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for an unknown css value",
	kind: 'compile-error',
	compileOptions: {"css":"inline"},
	error: { code: "options_invalid_value" }
});
