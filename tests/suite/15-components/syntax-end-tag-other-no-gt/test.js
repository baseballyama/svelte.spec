import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag', 'markup.error.expected-token'],
	description: 'An end tag of another name with text before its > is expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
