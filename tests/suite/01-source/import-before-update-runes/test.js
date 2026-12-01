import { defineTest } from '#harness';

export default defineTest({
spec: ["source.import.before-after-update"],
	description: "beforeUpdate cannot be imported in runes mode",
	kind: 'compile-error',
	error: { code: "runes_mode_invalid_import" }
});
