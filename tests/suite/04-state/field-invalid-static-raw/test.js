import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-static"],
	description: "A static class field cannot be a $state.raw field",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
