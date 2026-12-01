import { defineTest } from '#harness';

export default defineTest({
	spec: ["block.close-mismatch"],
	description: "Closing an await block with {/key} is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
