import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.before-after-update"],
	description: "afterUpdate cannot be imported in runes mode, even under another local name",
	kind: 'compile-error',
	error: { code: "runes_mode_invalid_import" }
});
