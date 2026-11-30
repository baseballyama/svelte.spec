import { defineTest } from '#harness';

export default defineTest({
	spec: ['example.compile-error'],
	description: '$state used as an expression statement is rejected',
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
