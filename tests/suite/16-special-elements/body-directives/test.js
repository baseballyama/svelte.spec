import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.directives-allowed"],
	description: "Event attributes, use:, attachments, on: and bind:this are accepted on svelte:body",
	kind: 'compile',
	warnings: []
});
