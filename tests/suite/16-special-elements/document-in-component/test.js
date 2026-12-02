import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.placement'],
	description: 'svelte:document inside the content of a component is misplaced',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
