import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'A snippet parameter cannot be bound',
	kind: 'compile-error',
	error: { code: 'snippet_parameter_assignment' }
});
