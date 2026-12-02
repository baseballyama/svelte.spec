import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member"],
	description: "An initialized field and a constructor state field of the same name conflict; a static method of that name does not change this (port of validator/class-state-constructor-9)",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
