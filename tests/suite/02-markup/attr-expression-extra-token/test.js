import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.expected-token'],
	description: 'An attribute expression followed by something other than `}` is expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
