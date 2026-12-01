import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate-member-plain"],
	description: "A method and a plain field with the same name in runes mode",
	kind: 'compile-error',
	error: { code: 'duplicate_class_field' }
});
