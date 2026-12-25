import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.const'],
	description: 'In legacy mode, assigning an exported const in a template expression is rejected with constant_assignment (expected failure: the reference reports state_invalid_export although there is no state)',
	kind: 'compile-error',
	error: { code: 'constant_assignment' }
});
