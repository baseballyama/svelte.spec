import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "Text that is not CSS is rejected",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
