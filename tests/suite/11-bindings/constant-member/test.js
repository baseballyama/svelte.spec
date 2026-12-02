import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'A member of an object held by a const binding may be bound: only the binding itself is constant',
	kind: 'compile',
	warnings: []
});
