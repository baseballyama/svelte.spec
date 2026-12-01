import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.duplicate"],
	description: "Two <svelte:options> elements",
	kind: 'compile-error',
	error: { code: "svelte_meta_duplicate" }
});
