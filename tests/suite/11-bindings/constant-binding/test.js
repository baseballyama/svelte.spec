import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'bind: to a const binding is rejected with constant_binding',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
