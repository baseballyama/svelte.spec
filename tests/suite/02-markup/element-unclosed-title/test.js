import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.element-unclosed'],
	description: 'A title element outside svelte:head is a regular element: a source text that ends inside it is rejected with element_unclosed',
	kind: 'compile-error',
	error: { code: 'element_unclosed' }
});
