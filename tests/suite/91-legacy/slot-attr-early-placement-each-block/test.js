import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'An element with a slot attribute inside an each block in a component is rejected (ported from validator/component-slotted-each-block)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
