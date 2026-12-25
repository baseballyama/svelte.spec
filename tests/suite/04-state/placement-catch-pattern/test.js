import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.placement.invalid'],
	description: '$state in a default value of a catch pattern',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
