import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.name-default'],
	description: 'A slot element may not be named default',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_name_default' }
});
