import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.no-content'],
	description: 'svelte:window with text content',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
