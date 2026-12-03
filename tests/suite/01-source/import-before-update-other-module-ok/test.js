import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.before-after-update"],
	description: "Only imports from the module specifier svelte are checked (near miss)",
	kind: 'compile',
	warnings: []
});
