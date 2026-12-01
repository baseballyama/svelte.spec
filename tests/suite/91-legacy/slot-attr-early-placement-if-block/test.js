import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'An element with a slot attribute inside a block inside a component element is not a direct child of it',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
