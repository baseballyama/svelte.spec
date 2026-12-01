import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.invalid-attribute"],
	description: "Attribute names of svelte:boundary are case-sensitive",
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute' }
});
