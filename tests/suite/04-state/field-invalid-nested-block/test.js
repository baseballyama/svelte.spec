import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-nested"],
	description: "this.x = $state(...) inside a block of the constructor is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
