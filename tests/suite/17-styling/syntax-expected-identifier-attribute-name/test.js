import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-identifier"],
	description: 'An attribute selector without a name before its matcher is rejected',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
