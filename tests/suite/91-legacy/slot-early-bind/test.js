import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.attribute'],
	description: 'A bind: directive on a slot element is rejected',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_attribute' }
});
