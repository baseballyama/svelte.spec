import { defineTest } from '#harness';

export default defineTest({
	spec: ["mode.await-template"],
	description: "await in an attribute value selects runes mode",
	kind: 'compile-error',
	compileOptions: { experimental: { async: true } },
	error: { code: "legacy_export_invalid" }
});
