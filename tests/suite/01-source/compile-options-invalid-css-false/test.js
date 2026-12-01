import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.css-value"],
	description: "options_invalid_value for css: false",
	kind: 'compile-error',
	compileOptions: {"css":false},
	error: { code: "options_invalid_value" }
});
