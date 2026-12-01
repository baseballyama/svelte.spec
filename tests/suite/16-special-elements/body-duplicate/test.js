import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.duplicate"],
	description: "Two svelte:body elements",
	kind: 'compile-error',
	error: { code: 'svelte_meta_duplicate' }
});
