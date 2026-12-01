import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-document.no-content"],
	description: "svelte:document with an end tag and no content is accepted",
	kind: 'compile',
	warnings: []
});
