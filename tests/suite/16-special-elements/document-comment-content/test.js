import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-document.no-content'],
	description: 'svelte:document with a comment as content',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
