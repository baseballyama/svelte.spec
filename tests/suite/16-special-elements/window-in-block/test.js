import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.placement"],
	description: "svelte:window inside an if block",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_placement' }
});
