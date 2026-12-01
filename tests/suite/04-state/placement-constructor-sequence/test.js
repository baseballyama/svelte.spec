import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.constructor-return"],
	description: "this.x = $state(...) as an operand of a sequence expression in a constructor is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
