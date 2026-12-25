import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.placement.invalid'],
	description: '$state() in the default value of a parameter of a bind: setter is rejected',
	compileOptions: { runes: true },
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
