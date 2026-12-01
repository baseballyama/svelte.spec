import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "A state field in the class body and one in the constructor with the same name",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
