import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.derived-module-specifier"],
	description: "export { d } of a derived in the module script",
	kind: 'compile-error',
	error: { code: "derived_invalid_export" }
});
