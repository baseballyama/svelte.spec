import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.binding-const'],
	description: 'Binding a component prop to a const is rejected',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
