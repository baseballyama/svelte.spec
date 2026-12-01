import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.invalid-attribute-value"],
	description: "A boundary attribute with several chunks",
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute_value' }
});
