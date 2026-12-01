import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.undefined"],
	description: "export { nope } of an undeclared name in the module script",
	kind: 'compile-error',
	error: { code: "export_undefined" }
});
