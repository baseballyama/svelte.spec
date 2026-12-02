import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.module-script"],
	description: "An exported module-script state variable reassigned in an exported function is rejected (port of compiler-errors/export-state-module)",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
