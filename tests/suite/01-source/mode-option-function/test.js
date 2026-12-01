import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-function", "options.runes"],
	description: "A runes function is called with { filename }",
	kind: 'compile-error',
	compileOptions: { runes: ({ filename }) => filename.endsWith('main.svelte') },
	error: { code: "legacy_export_invalid" }
});
