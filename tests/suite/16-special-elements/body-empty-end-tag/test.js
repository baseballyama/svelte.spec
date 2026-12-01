import { defineTest } from '#harness';

export default defineTest({
	spec: ["svelte-body.no-content"],
	description: "svelte:body with an end tag and no content is accepted",
	kind: 'compile',
	warnings: []
});
