import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.snippet-parameters.no-strings","notation.syntax-error.js-parse-error"],
	description: "A ) inside a string literal in snippet parameters ends the parameter list",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "js_parse_error" }
});
