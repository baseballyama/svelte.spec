import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.attributes"],
	description: "An attachment on svelte:head is rejected",
	kind: 'compile-error',
	error: { code: 'svelte_head_illegal_attribute' }
});
