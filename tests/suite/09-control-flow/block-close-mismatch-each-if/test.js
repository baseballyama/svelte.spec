import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-mismatch"],
	description: "Closing an if block with {/each} is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
