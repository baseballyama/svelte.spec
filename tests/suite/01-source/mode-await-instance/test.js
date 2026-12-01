import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.await-instance"],
	description: "Top-level await in the instance script selects runes mode",
	kind: 'compile-error',
	compileOptions: {"experimental":{"async":true}},
	error: { code: "legacy_export_invalid" }
});
