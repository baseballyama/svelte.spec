import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.duplicate"],
	description: "Two svelte:head elements",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
