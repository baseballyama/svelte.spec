import { defineTest } from '#harness';

export default defineTest({
spec: ["options.element.immutable-runes"],
	description: "immutable in <svelte:options> does not warn in legacy mode (near miss)",
	kind: 'compile',
	warnings: []
});
