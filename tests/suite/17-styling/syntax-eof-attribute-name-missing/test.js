import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-identifier'],
	description: 'The end of the source where the name of an attribute selector is required is rejected with css_expected_identifier',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
