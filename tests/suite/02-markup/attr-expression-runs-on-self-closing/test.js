import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.expression-runs-on'],
	description: 'An attribute expression without its } before /> gives expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
