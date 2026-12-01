import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.placement'],
	description: 'A svelte:fragment inside an each block inside a component element is not a direct child of it',
	kind: 'compile-error',
	error: { code: 'svelte_fragment_invalid_placement' }
});
