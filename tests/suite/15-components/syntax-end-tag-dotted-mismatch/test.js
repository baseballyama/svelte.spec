import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag'],
	description: 'The end tag of a dotted component element must repeat every part of the name with the same case',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
