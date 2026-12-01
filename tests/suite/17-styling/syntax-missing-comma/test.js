import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "Text after a complete compound selector is read as another compound selector, so a stray ) is css_expected_identifier rather than expected_token",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
