import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.invalid"],
	description: "$state as a call argument in a Svelte module is rejected (port of compiler-errors/runes-wrong-state-placement)",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
