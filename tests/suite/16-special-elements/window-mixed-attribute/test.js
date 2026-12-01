import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.attributes"],
	description: "An event attribute with several chunks is rejected",
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
