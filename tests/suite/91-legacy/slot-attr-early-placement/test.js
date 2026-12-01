import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'An element with a slot attribute must be a direct child of a component',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
