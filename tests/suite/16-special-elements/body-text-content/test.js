import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.no-content'],
	description: 'svelte:body with text content',
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
