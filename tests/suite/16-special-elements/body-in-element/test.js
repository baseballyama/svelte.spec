import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.placement"],
	description: "svelte:body inside an element",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
