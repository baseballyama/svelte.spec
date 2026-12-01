import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.optional-call"],
	description: "An optional call $state?.(0) is not a rune call and is rejected as an initializer",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
