import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.accessors-runes"],
	description: "accessors in <svelte:options> does not warn in legacy mode (near miss)",
	kind: 'compile',
	warnings: []
});
