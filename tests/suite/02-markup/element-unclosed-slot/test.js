import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.element-unclosed'],
	description: 'A source text that ends inside a legacy slot element is rejected with block_unclosed, also inside a regular element',
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
