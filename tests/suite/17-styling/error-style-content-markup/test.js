import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "Markup read as the content of an unclosed style element is rejected with css_expected_identifier (ported from the reference test compiler-errors/style-unclosed)",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
