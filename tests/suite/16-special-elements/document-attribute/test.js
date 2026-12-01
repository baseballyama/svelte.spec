import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-document.attributes"],
	description: "A non-event attribute on svelte:document is rejected",
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
