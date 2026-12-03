import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.unquoted-sequence'],
	description: 'A stray `}` after an unquoted expression value is a second (text) chunk, which runes mode rejects',
	kind: 'compile-error',
	error: { code: 'attribute_unquoted_sequence' }
});
