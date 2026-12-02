import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'An element with a slot attribute inside an element that is itself slotted into a component is rejected (ported from compiler-errors/component-slot-nested-error)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
