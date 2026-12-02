import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "A string-literal state field and a this[literal] declaration of the same name are duplicates (port of validator/class-state-constructor-5)",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
