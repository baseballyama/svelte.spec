import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.syntax-error.expected-token'],
	description: 'The source text ends after the arguments of a debug tag, where the closing brace is missing',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
