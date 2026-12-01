import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-head.title.content"],
	description: "A title element with text and expression tags is accepted",
	kind: 'compile',
	warnings: []
});
