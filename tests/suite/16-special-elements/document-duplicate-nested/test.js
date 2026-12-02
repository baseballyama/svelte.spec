import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.duplicate'],
	description: 'A second, misplaced svelte:document is rejected as a duplicate (the duplicate check comes first)',
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
