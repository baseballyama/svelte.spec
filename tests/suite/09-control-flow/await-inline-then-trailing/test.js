import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.syntax"],
	description: "Only one pattern may follow then",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
