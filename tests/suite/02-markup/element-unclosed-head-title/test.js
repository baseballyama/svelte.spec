import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.element-unclosed'],
	description: 'A source text that ends inside a title element of svelte:head is rejected with block_unclosed',
	kind: 'compile-error',
	error: { code: 'block_unclosed' }
});
