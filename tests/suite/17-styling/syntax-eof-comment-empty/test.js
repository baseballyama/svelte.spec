import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-token-eof'],
	description: 'The end of the source right after the /* of a comment is rejected with expected_token, as with text after /*',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
