import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.no-content'],
	description: 'svelte:window with a block as content',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
