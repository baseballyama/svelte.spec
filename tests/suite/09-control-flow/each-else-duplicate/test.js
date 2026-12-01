import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.else-duplicate"],
	description: "A second {:else} is rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
