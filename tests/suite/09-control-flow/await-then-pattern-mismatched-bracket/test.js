import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pattern'],
	description: 'A `[` of the value pattern in a continuation tag closed by `}` is rejected with expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
