import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag', 'each.index-identifier'],
	description: 'The end of input where the index of an each block is missing is expected_identifier',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'expected_identifier' }
});
