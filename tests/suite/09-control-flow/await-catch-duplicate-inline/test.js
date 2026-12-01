import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.clause-duplicate"],
	description: "A {:catch} clause after an inline catch is rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
