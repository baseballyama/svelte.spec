import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.clause-duplicate"],
	description: "Two {:then} clauses are rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
