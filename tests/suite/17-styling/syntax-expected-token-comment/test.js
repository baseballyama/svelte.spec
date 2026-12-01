import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-token"],
	description: "An unterminated comment is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
