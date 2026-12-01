import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.placement"],
	description: "svelte:window inside component content",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
