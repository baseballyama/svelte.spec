import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "A selector list that ends with a comma is rejected",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
