import { defineTest } from '#harness';

export default defineTest({
	spec: ["key.syntax"],
	description: "A key block requires an expression",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
