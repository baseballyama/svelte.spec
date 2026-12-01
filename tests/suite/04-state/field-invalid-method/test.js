import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-nested"],
	description: "this.x = $state(...) in a method other than the constructor is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
