import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.rune-reference"],
	description: "A rune in the module script selects runes mode",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
