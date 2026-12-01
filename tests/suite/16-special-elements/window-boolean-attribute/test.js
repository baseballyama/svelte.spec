import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.attributes"],
	description: "An on attribute without value on svelte:window is rejected",
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
