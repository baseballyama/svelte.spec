import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: "Text that is not CSS is rejected with css_expected_identifier (ported from the reference test compiler-errors/css)",
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
