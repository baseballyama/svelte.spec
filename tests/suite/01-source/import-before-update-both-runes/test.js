import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.before-after-update"],
	description: "beforeUpdate and afterUpdate imported together in runes mode (svelte:options runes)",
	kind: 'compile-error',
	error: { code: "runes_mode_invalid_import" }
});
