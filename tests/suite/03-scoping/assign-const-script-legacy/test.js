import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const'],
	description: 'With runes: false, a compound assignment to a top-level const at the top level of the instance script is rejected',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_assignment' }
});
