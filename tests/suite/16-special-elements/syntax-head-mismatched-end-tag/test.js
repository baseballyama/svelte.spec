import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.syntax"],
	description: "An end tag that names no open element inside svelte:head is rejected",
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
