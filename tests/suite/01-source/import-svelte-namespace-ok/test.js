import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.before-after-update"],
	description: "A namespace import of svelte is not checked (near miss)",
	kind: 'compile',
	warnings: []
});
