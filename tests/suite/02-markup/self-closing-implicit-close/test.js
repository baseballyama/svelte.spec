import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.warning.self-closing', 'html.autoclose.warning-end'],
	description: 'An implicitly closed element whose content ends with "/" and one code point is not self-closing (expected to fail on the reference, which also emits element_invalid_self_closing_tag)',
	kind: 'compile-warning',
	warnings: ['element_implicitly_closed']
});
