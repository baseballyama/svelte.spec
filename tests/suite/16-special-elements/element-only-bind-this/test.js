import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.missing-this"],
	description: "bind:this is not a this attribute",
	kind: 'compile-error',
	error: { code: 'svelte_element_missing_this' }
});
