import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.css-value"],
	description: "options_invalid_value for css: \"none\"",
	kind: 'compile-error',
	compileOptions: {"css":"none"},
	error: { code: "options_invalid_value" }
});
