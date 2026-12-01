import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.rune-reference"],
	description: "typeof $host is a rune reference",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
