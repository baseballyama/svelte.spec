import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.expected-whitespace","conformance.diag.compile-error","conformance.diag.code-form"],
	description: "Required white space between #if and a parenthesized expression is missing",
	kind: 'compile-error',
	error: { code: "expected_whitespace" }
});
