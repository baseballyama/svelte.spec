import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.fragment.early.placement'],
	description: 'svelte:fragment nested in an element inside a component is rejected',
	kind: 'compile-error',
	error: { code: 'svelte_fragment_invalid_placement' }
});
