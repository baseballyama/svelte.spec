import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.no-content"],
	description: "White space content in svelte:window is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_meta_invalid_content' }
});
