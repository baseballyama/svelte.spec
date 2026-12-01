import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.const-tag"],
	description: "$state(...) cannot initialize a {@const} declaration",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
