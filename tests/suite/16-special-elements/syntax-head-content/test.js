import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.syntax"],
	description: "svelte:head with content and end tag",
	kind: 'compile',
	warnings: []
});
