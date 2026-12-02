import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.placement'],
	description: 'svelte:window inside svelte:element is misplaced',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
