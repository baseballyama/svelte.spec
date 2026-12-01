import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.internal-import"],
	description: "Importing beforeUpdate in a Svelte module",
	kind: 'compile-error',
	error: { code: "runes_mode_invalid_import" }
});
