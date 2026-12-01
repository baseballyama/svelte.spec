import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-true"],
	description: "<svelte:options runes /> forces runes mode",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
