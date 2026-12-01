import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.export"],
	description: "export const of a derived in a component instance script is rejected",
	kind: 'compile-error',
	error: { code: 'derived_invalid_export' }
});
