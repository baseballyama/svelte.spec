import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.unclosed', 'markup.comment.unterminated'],
	description: 'A comment in an unclosed block that is not closed before the end of input is expected_token, not block_unclosed',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'expected_token' }
});
