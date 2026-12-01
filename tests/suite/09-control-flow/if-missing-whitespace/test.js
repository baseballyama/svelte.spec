import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.syntax"],
	description: "White space is required after #if",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
