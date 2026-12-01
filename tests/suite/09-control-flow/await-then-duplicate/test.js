import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.clause-duplicate"],
	description: "A {:then} clause after an inline then is rejected with block_duplicate_clause",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
