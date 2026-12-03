import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.attributes'],
	description: 'An on attribute with a text value on svelte:document is rejected (fails only on the value)',
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
