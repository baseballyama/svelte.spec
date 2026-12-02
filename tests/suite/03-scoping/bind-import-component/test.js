import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.binding-const', 'scope.assign.import'],
	description: 'Binding a component prop to an import is rejected',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
