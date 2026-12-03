import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: 'An @ that is not followed by an identifier is rejected',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
