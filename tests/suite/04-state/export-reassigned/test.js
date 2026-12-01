import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.reassigned"],
	description: "An exported state variable that is reassigned is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
