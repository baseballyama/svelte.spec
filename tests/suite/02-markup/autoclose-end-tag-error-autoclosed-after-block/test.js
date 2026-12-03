import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.end-tag-error-autoclosed'],
	description: 'The end of a block that encloses an element closed by a start tag does not reset it: a later end tag that names the element is element_invalid_closing_tag_autoclosed',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag_autoclosed' }
});
