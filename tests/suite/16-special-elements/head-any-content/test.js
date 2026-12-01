import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.attributes"],
	description: "svelte:head without attributes accepts any content",
	kind: 'compile',
	warnings: []
});
