import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.invalid-value"],
	description: "options_invalid_value for css: true",
	kind: 'compile-error',
	compileOptions: {"css":true},
	error: { code: "options_invalid_value" }
});
