import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'Near miss of slot-attr-is-custom-element: the same markup without the is attribute has no owner and is rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
