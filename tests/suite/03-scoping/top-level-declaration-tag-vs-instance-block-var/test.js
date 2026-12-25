import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-namespace'],
	description: 'A var declared in a block is a binding of the instance scope',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
