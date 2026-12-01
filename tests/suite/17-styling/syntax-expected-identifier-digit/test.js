import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "A class name that starts with a digit is rejected",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
