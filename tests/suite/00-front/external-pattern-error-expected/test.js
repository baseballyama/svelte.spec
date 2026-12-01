import { defineTest } from '#harness';

export default defineTest({
	spec: ["notation.external.pattern.error-expected"],
	description: "A pattern that starts with a digit is rejected with expected_pattern",
	kind: 'compile-error',
	error: { code: "expected_pattern" }
});
