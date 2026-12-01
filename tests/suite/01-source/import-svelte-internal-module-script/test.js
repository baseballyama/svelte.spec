import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.internal-forbidden"],
	description: "Importing svelte/internal/* in the module script of a runes mode component",
	kind: 'compile-error',
	error: { code: "import_svelte_internal_forbidden" }
});
