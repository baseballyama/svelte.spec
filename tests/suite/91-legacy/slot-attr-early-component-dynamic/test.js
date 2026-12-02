import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static'],
	description: 'A component that is a direct child of a component element and has a slot attribute that is not text is rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid' }
});
