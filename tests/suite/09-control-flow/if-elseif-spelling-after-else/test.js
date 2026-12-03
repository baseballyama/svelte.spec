import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.continuation-precedence', 'if.elseif-spelling', 'if.else-duplicate'],
	description: '{:elseif b} after {:else} is rejected with block_invalid_elseif, not block_duplicate_clause',
	kind: 'compile-error',
	error: { code: 'block_invalid_elseif' }
});
