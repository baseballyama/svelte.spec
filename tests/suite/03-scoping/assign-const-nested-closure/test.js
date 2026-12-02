import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const', 'scope.resolution'],
	description: 'Assigning a top-level const from a function nested two levels deep is rejected: the target resolves to the const',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
