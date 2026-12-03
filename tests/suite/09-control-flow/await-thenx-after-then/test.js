import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.continuation-precedence', 'await.clause-duplicate'],
	description: '{:thenx} in an await block that already has a then clause is rejected with block_duplicate_clause, not expected_whitespace',
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
