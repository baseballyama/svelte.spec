import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.duplicate'],
	description: 'Two top-level svelte:head elements are rejected',
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
