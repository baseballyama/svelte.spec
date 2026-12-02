import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.placement'],
	description: 'svelte:document inside svelte:boundary is misplaced',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
