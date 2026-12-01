import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.reassigned-specifier"],
	description: "A reassigned state variable exported as default is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
