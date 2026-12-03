import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.end-tag-error', 'html.autoclose.end-tag-error-autoclosed'],
	description: 'Once the parent of the element closed by a start tag is closed, an end tag naming that element is element_invalid_closing_tag, not element_invalid_closing_tag_autoclosed',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
