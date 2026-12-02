import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.binding-const', 'scope.await'],
	description: 'A shorthand bind: to the value of a {:then} clause is rejected',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
