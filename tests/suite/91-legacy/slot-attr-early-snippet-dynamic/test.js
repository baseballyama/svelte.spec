import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'A slot attribute with an expression value on a direct child of a snippet block is rejected (near miss: slot-attr-snippet, a text value, is accepted)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
