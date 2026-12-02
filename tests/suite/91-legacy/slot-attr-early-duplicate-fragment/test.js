import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.duplicate'],
	description: 'A svelte:fragment and an element with the same slot attribute value are rejected',
	kind: 'compile-error',
	error: { code: 'slot_attribute_duplicate' }
});
