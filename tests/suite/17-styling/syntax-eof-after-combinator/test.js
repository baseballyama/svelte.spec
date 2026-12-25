import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.unexpected-eof'],
	description: 'The end of the source after a combinator is rejected with unexpected_eof, not css_expected_identifier',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
