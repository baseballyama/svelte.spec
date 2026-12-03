import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.internal-forbidden"],
	description: "Importing exactly svelte/internal in runes mode",
	kind: 'compile-error',
	error: { code: "import_svelte_internal_forbidden" }
});
