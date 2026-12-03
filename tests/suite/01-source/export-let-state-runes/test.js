import { defineTest } from '#harness';

export default defineTest({
	spec: ["source.export.let-runes"],
	description: "export let of a $state that is never reassigned, in runes mode, is legacy_export_invalid",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
