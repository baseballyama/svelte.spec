import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.no-implicit-close'],
	description: 'An end tag of an enclosing regular element does not implicitly close an open component element',
	kind: 'compile-error',
	error: { code: 'element_invalid_closing_tag' }
});
