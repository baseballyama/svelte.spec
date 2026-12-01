import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.reassigned-specifier"],
	description: "A reassigned state variable exported by a specifier is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
