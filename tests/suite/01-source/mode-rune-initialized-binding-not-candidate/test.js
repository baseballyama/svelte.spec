import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.rune-reference","mode.store-candidate"],
	description: "A binding named state initialized by a rune call does not make $state a store subscription",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
