import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.attributes'],
	description: 'A non-event attribute with an expression value on svelte:document is rejected (fails only on the name)',
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
