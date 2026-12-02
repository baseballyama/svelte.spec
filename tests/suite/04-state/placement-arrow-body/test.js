import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "A $state call as the expression body of an arrow function is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
