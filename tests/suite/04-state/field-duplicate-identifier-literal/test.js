import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "An identifier state field and a this[literal] declaration with the same name are duplicates (port of validator/class-state-constructor-6)",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
