import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.no-content"],
	description: "An element in svelte:body is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
