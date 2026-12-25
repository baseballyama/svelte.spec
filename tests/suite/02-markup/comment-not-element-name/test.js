import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.comment.unterminated'],
	description: '<!-- always begins a comment, never the name of an element',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
