import { defineTest } from '#harness';

export default defineTest({
	spec: ['a11y.missing-content'],
	description: 'Headings whose content is only white space (including a decoded U+00A0, removed by trim), a popover element, an img without alt or an empty element are reported; an HTML tag counts as content',
	kind: 'compile-warning',
	warnings: ['a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content', 'a11y_missing_content', 'a11y_missing_attribute']
});
