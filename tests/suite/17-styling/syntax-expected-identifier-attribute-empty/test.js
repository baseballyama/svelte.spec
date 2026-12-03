import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: 'An attribute selector that contains only white space is rejected',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
