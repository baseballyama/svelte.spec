import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.syntax"],
	description: "{:thenv} is rejected: white space is required before the pattern",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
