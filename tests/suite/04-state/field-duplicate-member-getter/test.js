import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member"],
	description: "A state field and a getter with the same name",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
