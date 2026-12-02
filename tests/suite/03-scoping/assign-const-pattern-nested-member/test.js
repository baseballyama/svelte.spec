import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.patterns', 'scope.assign.const'],
	description: 'A const binding nested in an object pattern inside an array pattern is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
