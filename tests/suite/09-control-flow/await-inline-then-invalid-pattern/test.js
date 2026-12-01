import { defineTest } from '#harness';

export default defineTest({
	spec: ["await.pattern"],
	description: "The inline then value must be an identifier or destructuring pattern",
	kind: 'compile-error',
	error: { code: 'expected_pattern' }
});
