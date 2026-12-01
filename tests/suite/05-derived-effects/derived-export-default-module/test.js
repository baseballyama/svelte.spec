import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.export"],
	description: "export default of a derived binding in a module is rejected",
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
