import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'In legacy mode a binding introduced by a let: directive cannot be bound',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'constant_binding' }
});
