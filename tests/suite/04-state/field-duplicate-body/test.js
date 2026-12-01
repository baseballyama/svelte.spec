import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "Two state fields with the same name in the class body",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
