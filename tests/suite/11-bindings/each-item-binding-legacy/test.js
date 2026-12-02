import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'In legacy mode an each item may be bound (it is not rejected with each_item_invalid_assignment)',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
