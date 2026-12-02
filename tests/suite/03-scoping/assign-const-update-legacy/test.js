import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const'],
	description: 'With runes: false, an update expression on a top-level const is rejected',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_assignment' }
});
