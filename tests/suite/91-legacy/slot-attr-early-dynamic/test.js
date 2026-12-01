import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'The value of a slot attribute on slot content must be text',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
