import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.unexpected-eof', 'markup.error.expected-token'],
	description: 'The source text ends after the / of a start tag',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
