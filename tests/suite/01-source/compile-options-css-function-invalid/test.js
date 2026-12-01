import { defineTest } from '#harness';

export default defineTest({
spec: ["options.compile.css-function"],
	description: "The result of a css function is validated",
	kind: 'compile-error',
	compileOptions: { css: () => 'inline' },
	error: { code: "options_invalid_value" }
});
