import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.internal-import"],
	description: "Importing svelte/internal in a Svelte module",
	kind: 'compile-error',
	error: { code: "import_svelte_internal_forbidden" }
});
