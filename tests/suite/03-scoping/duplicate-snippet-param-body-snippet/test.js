import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.snippet'],
	description: 'A snippet block at the top level of a snippet body cannot have the name of a parameter',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'declaration_duplicate' }
});
