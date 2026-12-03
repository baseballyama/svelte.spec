import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag'],
	description: 'The end of input inside a string literal of a destructuring value pattern of an await block is unterminated_string_constant',
	kind: 'compile-error',
	error: { code: 'unterminated_string_constant' }
});
