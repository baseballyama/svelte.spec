import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.default-specifier"],
	description: "export { a as default } from '...' in the module script",
	kind: 'compile-error',
	error: { code: "module_illegal_default_export" }
});
