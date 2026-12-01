import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag'],
	description: 'The end tag of a component element must repeat its name exactly, including case',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
