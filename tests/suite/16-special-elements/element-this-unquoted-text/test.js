import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-element.invalid-this-warning"],
	description: "An unquoted text value of this warns",
	kind: 'compile-warning',
	warnings: ["svelte_element_invalid_this"]
});
