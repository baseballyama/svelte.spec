import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.export"],
	description: "export { name } of a derived in a module is rejected",
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
