import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.regular-elsewhere"],
	description: "A title inside component content in svelte:head is not a title element",
	kind: 'compile',
	warnings: []
});
