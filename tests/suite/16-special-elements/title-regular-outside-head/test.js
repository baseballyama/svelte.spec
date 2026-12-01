import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.regular-elsewhere"],
	description: "A title outside svelte:head is a regular element",
	kind: 'compile',
	warnings: []
});
