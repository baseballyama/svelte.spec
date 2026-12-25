import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-identifier'],
	description: 'The namespace prefix *| without a local name is rejected',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
