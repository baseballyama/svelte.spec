import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-plain"],
	description: "Two static methods with the same name are rejected with duplicate_class_field",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
