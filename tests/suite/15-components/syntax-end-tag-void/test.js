import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag', 'markup.void.end-tag'],
	description: 'An end tag with the name of a void element inside a component element is void_element_invalid_content',
	kind: 'compile-error',
	error: { code: 'void_element_invalid_content' }
});
