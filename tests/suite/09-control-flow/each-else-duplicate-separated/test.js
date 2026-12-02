import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.else-duplicate'],
	description: "A second else clause after content is rejected with block_duplicate_clause (svelte compiler-errors test each-block-duplicate-else)",
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
