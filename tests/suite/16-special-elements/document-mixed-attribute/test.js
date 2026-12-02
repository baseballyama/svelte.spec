import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.attributes'],
	description: 'An attribute value with several chunks on svelte:document',
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
