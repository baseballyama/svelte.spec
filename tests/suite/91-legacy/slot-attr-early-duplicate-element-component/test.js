import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate'],
	description: 'An element and a component with the same slot attribute value are rejected (ported from compiler-errors/component-slot-duplicate-error-6)',
	kind: 'compile-error',
	error: { code: 'slot_attribute_duplicate' }
});
