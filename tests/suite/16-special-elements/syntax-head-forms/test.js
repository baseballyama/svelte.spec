import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.syntax"],
	description: "svelte:head may be self-closing or have content and an end tag with white space before >",
	kind: 'compile',
	warnings: []
});
