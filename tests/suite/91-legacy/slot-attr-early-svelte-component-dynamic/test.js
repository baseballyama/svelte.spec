import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'A slot attribute with an expression value on a direct child of svelte:component is rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
