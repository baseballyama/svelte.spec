import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "A member access on the result of $state(...) is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
