import { defineTest } from '#harness';

export default defineTest({
	spec: ["if.syntax"],
	description: "White space is required between if and the expression of an else if clause",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
