import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'The owner of a slot attribute is the nearest component or custom element: an element nested in a component that is itself inside a custom element is rejected when it is not a direct child of the component (ported from validator/component-slotted-custom-element-2)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
