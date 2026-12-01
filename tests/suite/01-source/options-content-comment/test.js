import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.content"],
	description: "<svelte:options> with a comment as content",
	kind: 'compile-error',
	error: { code: "svelte_meta_invalid_content" }
});
