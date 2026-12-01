import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.internal-legacy"],
	description: "Importing svelte/internal is not an early error in legacy mode",
	kind: 'compile',
});
