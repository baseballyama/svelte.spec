import { defineTest } from '#harness';

export default defineTest({
	spec: ['css.syntax.accept'],
	description: 'The same content without text after the end tag that closes the comment is rejected',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
