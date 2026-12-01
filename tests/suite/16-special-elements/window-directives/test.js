import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.directives-allowed"],
	description: "bind:, use:, attachments and on: are accepted on svelte:window",
	kind: 'compile',
	warnings: []
});
