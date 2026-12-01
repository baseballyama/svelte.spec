import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.name'],
	description: 'A name attribute without a value on a slot element is rejected',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_name' }
});
