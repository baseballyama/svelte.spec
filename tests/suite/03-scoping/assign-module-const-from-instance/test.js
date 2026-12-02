import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const', 'scope.module-scope'],
	description: 'Assigning a const of the module script from a template expression is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
