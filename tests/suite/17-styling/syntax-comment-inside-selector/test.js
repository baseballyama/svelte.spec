import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "A comment inside a complex selector is rejected",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
