import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-operator"],
	description: "Assigning $state(...) to a member of an object other than this is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
