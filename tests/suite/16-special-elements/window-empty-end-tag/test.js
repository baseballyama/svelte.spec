import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-window.no-content"],
	description: "svelte:window with an end tag and no content is accepted",
	kind: 'compile',
	warnings: []
});
