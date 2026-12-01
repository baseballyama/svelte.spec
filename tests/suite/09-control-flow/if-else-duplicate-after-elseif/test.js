import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.else-duplicate"],
	description: "A second {:else} after an else if chain is rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
