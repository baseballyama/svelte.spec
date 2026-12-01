import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'Binding to a property of an each item is accepted',
	kind: 'compile',
	warnings: []
});
