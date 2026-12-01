import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.syntax"],
	description: "White space is required after #await",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
