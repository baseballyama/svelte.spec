import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.expression.next-token","notation.syntax-error.js-parse-error"],
	description: "The token after a template expression must be a valid ECMAScript token",
	kind: 'compile-error',
	error: { code: "js_parse_error" }
});
