import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'The slot attribute of svelte:fragment must be text',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
