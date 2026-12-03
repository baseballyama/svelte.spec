import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag'],
	description: 'The end of input inside a template literal of a destructuring context pattern is unterminated_string_constant',
	kind: 'compile-error',
	error: { code: 'unterminated_string_constant' }
});
