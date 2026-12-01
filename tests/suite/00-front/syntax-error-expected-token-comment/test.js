import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.syntax-error.expected-token"],
	description: "An HTML comment without --> is rejected with expected_token",
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: "expected_token" }
});
