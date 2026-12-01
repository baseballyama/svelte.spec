import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.early.attribute'],
	description: 'A slot element may only have attributes, spread attributes and let: directives',
	kind: 'compile-error',
	error: { code: 'slot_element_invalid_attribute' }
});
