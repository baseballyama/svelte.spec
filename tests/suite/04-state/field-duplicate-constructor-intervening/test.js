import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "A second constructor declaration of the same state field is a duplicate even after an ordinary assignment (port of validator/class-state-constructor-2)",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
