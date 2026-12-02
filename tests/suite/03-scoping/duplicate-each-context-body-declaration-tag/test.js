import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate', 'scope.each'],
	description: 'A declaration tag at the top level of an each body cannot redeclare the index',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
