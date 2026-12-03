import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'A slot attribute without a value on a direct child of a component element is rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
