import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const', 'scope.expr.scope'],
	description: 'Assigning a top-level const from a function declared inside a template arrow function is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
