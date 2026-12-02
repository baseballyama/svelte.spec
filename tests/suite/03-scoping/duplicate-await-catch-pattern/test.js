import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.await'],
	description: 'A name may not occur twice in the {:catch} pattern',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'declaration_duplicate' }
});
