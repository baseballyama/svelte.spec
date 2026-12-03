import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.import-hoisting'],
	description: 'An instance import and a module-script import of the same name are two bindings of the module scope',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
