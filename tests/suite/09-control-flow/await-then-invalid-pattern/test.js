import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.pattern"],
	description: "The then value must be an identifier or destructuring pattern",
	kind: 'compile-error',
	error: { code: 'expected_pattern' }
});
