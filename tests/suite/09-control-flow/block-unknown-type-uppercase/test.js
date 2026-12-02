import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.unknown-type'],
	description: 'Block names are case-sensitive: {#If x} is rejected with expected_block_type',
	kind: 'compile-error',
	error: { code: 'expected_block_type' }
});
