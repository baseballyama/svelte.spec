import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.value-binding'],
	description: "Binding to the error of a catch clause is rejected with constant_binding",
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
