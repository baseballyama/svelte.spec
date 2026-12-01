import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.attributes"],
	description: "A text-valued event-like attribute on svelte:window is rejected",
	kind: 'compile-error',
	error: { code: 'illegal_element_attribute' }
});
