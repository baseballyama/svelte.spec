import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-document.directives-allowed"],
	description: "Event attributes, bind:, use:, attachments and on: are accepted on svelte:document",
	kind: 'compile',
	warnings: []
});
