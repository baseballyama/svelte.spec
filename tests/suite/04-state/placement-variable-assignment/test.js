import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "Assigning $state(...) to a variable is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
