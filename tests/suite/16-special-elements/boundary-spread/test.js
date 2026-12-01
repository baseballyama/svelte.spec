import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-boundary.invalid-attribute"],
	description: "A spread attribute on svelte:boundary",
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute' }
});
