import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.name'],
	description: 'A name attribute of a slot element whose quoted value is a single expression tag is rejected',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_name' }
});
