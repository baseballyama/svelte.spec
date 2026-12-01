import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.constructor-return"],
	description: "this.x = $state(...) inside a return statement of a constructor is rejected (expected failure: the reference accepts it)",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
