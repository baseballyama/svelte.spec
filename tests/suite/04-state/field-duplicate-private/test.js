import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "A private state field declared twice",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
