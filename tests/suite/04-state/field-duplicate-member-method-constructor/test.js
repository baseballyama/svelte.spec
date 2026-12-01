import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member"],
	description: "A method and a state field declared in the constructor with the same name",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
