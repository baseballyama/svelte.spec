import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-true", "options.runes"],
	description: "The runes compile option forces runes mode",
	kind: 'compile-error',
	compileOptions: {"runes":true},
	error: { code: "legacy_export_invalid" }
});
