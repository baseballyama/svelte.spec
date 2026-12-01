import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.derived-store-import"],
	description: "$derived is a rune even when derived is imported from svelte/store",
	kind: 'compile-error',
	error: { code: "legacy_export_invalid" }
});
