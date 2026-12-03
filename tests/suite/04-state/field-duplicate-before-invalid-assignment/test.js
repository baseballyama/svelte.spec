import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate", "state.field.invalid-assignment"],
	description: "A duplicate state field declaration is reported instead of state_field_invalid_assignment",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
