import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.top-level-namespace'],
	description: 'A top-level let declaration tag cannot have the name of an instance declaration',
	kind: 'compile-error',
	error: { code: 'declaration_duplicate' }
});
