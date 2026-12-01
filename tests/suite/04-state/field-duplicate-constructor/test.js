import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.duplicate"],
	description: "Two state field declarations with the same name in the constructor",
	kind: 'compile-error',
	error: { code: 'state_field_duplicate' }
});
