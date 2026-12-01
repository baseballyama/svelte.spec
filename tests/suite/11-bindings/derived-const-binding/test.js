import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.accessors.derived', 'bind.early.assignment'],
	description: 'Binding a derived declared with const is rejected with constant_binding (near miss of a derived declared with let)',
	kind: 'compile-error',
	error: { code: 'constant_binding' }
});
