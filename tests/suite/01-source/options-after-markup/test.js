import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.placement"],
	description: "<svelte:options> may appear anywhere at the top level (near miss)",
	kind: 'compile',
	warnings: []
});
