import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'The catch error of an await block cannot be bound',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
