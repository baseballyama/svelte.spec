import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-bindings'],
	description: 'In runes mode, bind:this whose target is an each item binding is rejected with each_item_invalid_assignment',
	kind: 'compile-error',
	error: { code: 'each_item_invalid_assignment' }
});
