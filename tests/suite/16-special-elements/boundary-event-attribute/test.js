import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.invalid-attribute'],
	description: 'An event attribute other than onerror on svelte:boundary',
	kind: 'compile-error',
	error: { code: 'svelte_boundary_invalid_attribute' }
});
