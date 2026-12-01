import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.attributes"],
	description: "A title in a block inside svelte:head is a title element",
	kind: 'compile-error',
	error: { code: 'title_illegal_attribute' }
});
