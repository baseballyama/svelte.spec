import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.duplicate"],
	description: "svelte:head nested in svelte:head is a duplicate",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
