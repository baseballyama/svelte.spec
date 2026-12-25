import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const'],
	description: 'An assignment to a constant in the default value of a parameter of a bind: setter is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
