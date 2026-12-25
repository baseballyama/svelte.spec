import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.placement', 'svelte-head.duplicate'],
	description: 'A misplaced svelte:head that comes before another one is reported for its placement, not as a duplicate',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
