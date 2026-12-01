import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-nested"],
	description: "this.x = $state(...) in an arrow function stored in a field is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
