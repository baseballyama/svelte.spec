import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.continuation-invalid"],
	description: "{:elsewhere} is rejected with expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
