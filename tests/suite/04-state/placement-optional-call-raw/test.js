import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.optional-call"],
	description: "An optional call of $state.raw is placed under a ChainExpression and is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
