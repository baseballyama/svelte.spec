import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.expression"],
	description: "Tokens after the block expression are rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
