import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'In runes mode binding to an each item is rejected',
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
