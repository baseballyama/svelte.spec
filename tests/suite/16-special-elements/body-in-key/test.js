import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.placement"],
	description: "svelte:body inside a key block",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
