import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-document.duplicate"],
	description: "Two svelte:document elements",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
