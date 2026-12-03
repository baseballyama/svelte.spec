import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag'],
	description: 'An end tag that names only the root identifier of a dotted component name does not close it',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
