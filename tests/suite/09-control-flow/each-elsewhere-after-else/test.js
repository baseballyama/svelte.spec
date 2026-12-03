import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.continuation-precedence', 'each.else-duplicate', 'each.continuation-invalid'],
	description: '{:elsewhere} after {:else} in an each block is rejected with block_duplicate_clause, not expected_token',
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
