import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag', 'html.autoclose.end-tag-error-autoclosed'],
	description: 'An end tag of an element that a start tag closed implicitly inside a component element is element_invalid_closing_tag_autoclosed',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag_autoclosed' }
});
