import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate'],
	description: 'Two components with the same slot attribute value as direct children of a component element are rejected (ported from compiler-errors/component-slot-duplicate-error-5)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_duplicate' }
});
