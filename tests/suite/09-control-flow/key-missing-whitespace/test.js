import { defineTest } from '#harness';

export default defineTest({
	spec: ["key.syntax"],
	description: "White space is required after #key",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
