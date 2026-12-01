import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.star-as-default"],
	description: "export * as default from '...' in the module script",
	kind: 'compile-error',
	error: { code: "module_illegal_default_export" }
});
