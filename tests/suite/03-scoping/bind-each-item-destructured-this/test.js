import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.assign.each-item', 'scope.assign.binding-const'],
	description: 'In runes mode, bind:this to a name of a destructured each context is rejected with each_item_invalid_assignment',
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
