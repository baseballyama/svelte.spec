import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "White space is required after #each",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
