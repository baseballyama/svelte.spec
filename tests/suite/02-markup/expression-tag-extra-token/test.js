import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expected-token"],
	description: "An expression followed by a token other than } is expected_token",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
