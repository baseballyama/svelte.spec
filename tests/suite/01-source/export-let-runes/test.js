import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.let-runes"],
	description: "export let in the instance script of a runes mode component",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
