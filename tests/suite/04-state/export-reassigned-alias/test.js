import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.export.reassigned-specifier"],
	description: "A reassigned state variable exported under another name is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_export' }
});
