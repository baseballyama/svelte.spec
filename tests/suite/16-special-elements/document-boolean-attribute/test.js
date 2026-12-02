import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.attributes'],
	description: 'An event-named attribute without a value on svelte:document is not an event attribute',
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
