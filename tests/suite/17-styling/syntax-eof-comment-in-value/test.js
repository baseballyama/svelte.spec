import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-token-eof"],
	description: "The end of the source inside a comment within a declaration value is rejected with expected_token, not unexpected_eof",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
