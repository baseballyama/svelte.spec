import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.placement'],
	description: 'svelte:fragment must be a direct child of a component',
	kind: 'compile-error',
	error: { code: 'svelte_fragment_invalid_placement' }
});
