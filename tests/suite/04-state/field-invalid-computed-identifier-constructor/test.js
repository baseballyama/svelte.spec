import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.invalid-computed"],
	description: "this[identifier] = $state(...) in a constructor is rejected (port of validator/class-state-constructor-7)",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
