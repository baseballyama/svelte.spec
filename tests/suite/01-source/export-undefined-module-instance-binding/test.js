import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.undefined"],
	description: "The module script cannot export a binding of the instance script",
	kind: 'compile-error',
	error: { code: "export_undefined" }
});
