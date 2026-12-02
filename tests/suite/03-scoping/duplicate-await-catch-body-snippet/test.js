import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.await'],
	description: 'A snippet block at the top level of the catch branch cannot have the name of the catch error',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'declaration_duplicate' }
});
