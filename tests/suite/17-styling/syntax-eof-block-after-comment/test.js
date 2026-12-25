import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.expected-token-eof'],
	description: 'The end of the source after a complete comment in a block is rejected with expected_token, as without the comment',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
