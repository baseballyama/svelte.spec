import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.continuation-precedence', 'if.else-duplicate', 'if.continuation-invalid'],
	description: '{:elsewhere} after {:else} is rejected with block_duplicate_clause, not expected_token',
	kind: 'compile-error',
	error: { code: 'block_duplicate_clause' }
});
