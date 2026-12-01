import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.missing-this"],
	description: "svelte:element without this",
	kind: 'compile-error',
	error: { code: 'svelte_element_missing_this' }
});
