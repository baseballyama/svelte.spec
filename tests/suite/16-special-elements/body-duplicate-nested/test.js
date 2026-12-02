import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-body.duplicate'],
	description: 'A second, misplaced svelte:body is rejected as a duplicate',
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
