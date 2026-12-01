import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.instance-script"],
	description: "In the instance script, export var of a state variable that is reassigned is rejected with state_invalid_export",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
