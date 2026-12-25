import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-identifier'],
	description: 'A comment after a compound selector at the end of the source is read as the start of another compound selector',
	kind: 'compile-error',
	error: { code: 'css_expected_identifier' }
});
