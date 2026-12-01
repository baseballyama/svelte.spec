import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-document.no-content"],
	description: "An expression tag in svelte:document is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
