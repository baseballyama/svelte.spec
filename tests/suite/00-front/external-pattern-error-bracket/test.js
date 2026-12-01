import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.error-bracket"],
	description: "A pattern with mismatched brackets is rejected with expected_token",
	kind: 'compile-error',
	error: { code: "expected_token" }
});
