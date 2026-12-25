import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate'],
	description: 'An import of the instance script and a var declaration of the module script with the same name are duplicates',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
