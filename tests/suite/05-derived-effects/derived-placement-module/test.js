import { defineTest } from '#harness';

export default defineTest({
	spec: ["derived.placement.invalid"],
	description: "$derived used as an expression statement in a .svelte.js module is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
