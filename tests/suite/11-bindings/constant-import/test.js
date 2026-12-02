import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'An imported binding cannot be bound',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
