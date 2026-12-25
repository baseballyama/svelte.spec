import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment', 'scope.assign.binding-const'],
	description: 'In legacy mode, bind: to an exported const is rejected with constant_binding (expected failure: the reference reports state_invalid_export although there is no state)',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
