import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.content"],
	description: "<svelte:options></svelte:options> without content is allowed (near miss)",
	kind: 'compile',
	warnings: []
});
