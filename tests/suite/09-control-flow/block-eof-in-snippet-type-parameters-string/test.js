import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag'],
	description: 'The end of input inside a string literal in unclosed type parameters of a snippet block is unterminated_string_constant',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'unterminated_string_constant' }
});
