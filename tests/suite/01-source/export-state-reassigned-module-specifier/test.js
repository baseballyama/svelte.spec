import { defineTest } from '#harness';

export default defineTest({
spec: ["source.export.state-module-specifier"],
	description: "export { a } of reassigned state in the module script",
	kind: 'compile-error',
	error: { code: "state_invalid_export" }
});
