import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const'],
	description: 'Assigning a const of the module script is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
