import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.duplicate"],
	description: "A second, misplaced svelte:window is reported as a duplicate",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
