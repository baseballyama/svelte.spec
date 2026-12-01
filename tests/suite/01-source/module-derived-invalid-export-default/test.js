import { defineTest } from '#harness';

export default defineTest({
spec: ["source.module.derived-invalid-export"],
	description: "Exporting a derived as the default export",
	kind: 'compile-error',
	error: { code: "derived_invalid_export" }
});
