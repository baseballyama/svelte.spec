import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-assignment"],
	description: "Assigning a state field in a block of the constructor before its declaration",
	kind: 'compile-error',
	error: { code: 'state_field_invalid_assignment' }
});
