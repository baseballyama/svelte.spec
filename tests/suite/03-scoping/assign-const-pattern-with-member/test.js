import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.patterns', 'scope.assign.const'],
	description: 'A destructuring assignment whose pattern contains a const binding next to a member expression is rejected',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
