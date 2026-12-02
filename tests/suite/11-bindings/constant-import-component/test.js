import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'An imported binding cannot be bound to a component prop',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
