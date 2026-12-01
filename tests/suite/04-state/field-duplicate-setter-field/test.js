import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-plain"],
	description: "In runes mode, a setter followed by a non-static field of the same name is rejected with duplicate_class_field",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
