import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.deprecated'],
	description: 'A slot element in runes mode is warned about with slot_element_deprecated',
	kind: 'compile-warning',
	warnings: ['slot_element_deprecated']
});
