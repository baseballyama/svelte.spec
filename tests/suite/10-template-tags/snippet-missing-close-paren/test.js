import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax"],
	description: "A snippet parameter list without ) is rejected with expected_token (ported from compiler-errors/malformed-snippet-2)",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
