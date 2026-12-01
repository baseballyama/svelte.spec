import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.duplicate"],
	description: "Two svelte:window elements",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
