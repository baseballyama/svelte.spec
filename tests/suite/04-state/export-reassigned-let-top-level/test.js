import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.reassigned"],
	description: "An exported let state variable reassigned at the top level of a module is rejected (port of compiler-errors/runes-export-named-state)",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
