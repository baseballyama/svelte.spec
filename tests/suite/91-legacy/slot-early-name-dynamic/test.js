import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.name'],
	description: 'The name attribute of a slot element must be text',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_name' }
});
