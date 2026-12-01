import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.invalid-attribute-value"],
	description: "A text value of a boundary attribute",
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute_value' }
});
