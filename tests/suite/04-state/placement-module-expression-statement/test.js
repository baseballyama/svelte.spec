import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state(...) as an expression statement of a Svelte module is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
