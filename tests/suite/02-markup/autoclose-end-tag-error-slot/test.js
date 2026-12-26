import { defineTest } from '#harness';

export default defineTest({
	spec: ['html.autoclose.end-tag-error'],
	description: 'A slot element is not a regular element: the end tag of the enclosing element does not close it',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
