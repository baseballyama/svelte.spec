import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate'],
	description: 'The names of let: directives on a component and the declarations of its content are in one scope',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
