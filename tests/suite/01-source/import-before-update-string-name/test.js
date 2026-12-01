import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.import.before-after-update"],
	description: "beforeUpdate imported with a string-literal name in runes mode (the reference accepts it: proposed expected failure)",
	kind: "compile-error",
	error: {"code":"runes_mode_invalid_import"},
});
