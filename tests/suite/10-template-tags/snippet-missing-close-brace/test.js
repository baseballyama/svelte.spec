import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.syntax"],
	description: "A snippet opening tag whose parameter list is not followed by } is rejected with expected_token (ported from compiler-errors/malformed-snippet)",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
