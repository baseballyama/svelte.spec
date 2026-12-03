import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: 'A `[` of the context pattern closed by `}` is rejected with expected_token',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
