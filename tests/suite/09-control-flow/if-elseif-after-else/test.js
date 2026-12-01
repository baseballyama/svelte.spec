import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.else-duplicate"],
	description: "{:else if} after {:else} is rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
