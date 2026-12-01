import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment-field"],
	description: "A non-static class field with a computed literal key and an initializer that precedes the state field of the same name is rejected with state_field_invalid_assignment",
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
