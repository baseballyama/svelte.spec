import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "The key expression must be followed by )",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
