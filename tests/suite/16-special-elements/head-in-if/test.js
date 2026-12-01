import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.placement"],
	description: "svelte:head inside an if block",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
