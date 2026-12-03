import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.import-hoisting'],
	description: 'An instance import conflicts with a function declaration at the top level of the module script',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
