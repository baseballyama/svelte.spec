import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.unclosed', 'markup.error.unexpected-eof'],
	description: 'A source text that ends inside a start tag in the content of a component element is unexpected_eof, not block_unclosed',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
