import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.end-tag-error', 'html.autoclose.end-tag-error-autoclosed'],
	description: 'After the end of the block that contains the element closed by a start tag, the next end tag clears lastAutoClosed (HandleEndTag, step 5), although it closes another element than the parent',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
