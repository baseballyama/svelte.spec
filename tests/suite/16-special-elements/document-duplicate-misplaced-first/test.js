import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.placement', 'svelte-document.duplicate'],
	description: 'A misplaced svelte:document that comes before another one is reported for its placement, not as a duplicate',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
