import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-mismatch"],
	description: "Closing an each block with {/if} is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
