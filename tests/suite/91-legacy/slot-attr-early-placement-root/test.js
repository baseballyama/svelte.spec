import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'An element with a slot attribute outside any component or custom element is rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_invalid_placement' }
});
