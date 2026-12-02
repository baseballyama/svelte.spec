import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "A $state call as the argument of a return statement is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
