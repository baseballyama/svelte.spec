import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.internal-forbidden"],
	description: "Only import declarations are checked: a dynamic import() of svelte/internal is not an early error (near miss)",
	kind: 'compile',
	warnings: []
});
