import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.classify.slot-shadowroot'],
	description: 'Without a shadowrootmode attribute on an ancestor, a slot element is a legacy slot element, which runes mode reports (near miss)',
	kind: 'compile-warning',
	warnings: ['slot_element_deprecated']
});
