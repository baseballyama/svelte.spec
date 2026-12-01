import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "A string is not a valid pseudo-class argument",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
