import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-computed"],
	description: "A computed class field cannot be a state field",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
