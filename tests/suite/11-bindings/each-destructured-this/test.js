import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.assignment'],
	description: 'In runes mode a destructured each item cannot be the target of bind:this',
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
