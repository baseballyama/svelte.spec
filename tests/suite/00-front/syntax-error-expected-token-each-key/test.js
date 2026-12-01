import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.expected-token"],
	description: "An each key without its closing ) is rejected with expected_token",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
