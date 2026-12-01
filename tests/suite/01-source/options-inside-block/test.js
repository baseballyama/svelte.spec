import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.placement"],
	description: "<svelte:options> inside a block",
	kind: 'compile-error',
	error: { code: "svelte_meta_invalid_placement" }
});
