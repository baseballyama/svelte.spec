import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.internal-forbidden"],
	description: "Any specifier that begins with svelte/internal is rejected in runes mode",
	kind: 'compile-error',
	error: { code: "import_svelte_internal_forbidden" }
});
