import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment-field"],
	description: "A computed literal class field with an initializer and a state field of the same name declared in the constructor is rejected with state_field_invalid_assignment",
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
