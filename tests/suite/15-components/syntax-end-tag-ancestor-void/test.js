import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag', 'component.syntax.no-implicit-close', 'markup.void.end-tag'],
	description: 'The exceptions for the code of an end tag also apply inside an enclosing element',
	kind: 'compile-error',
	error: { code: 'void_element_invalid_content' }
});
