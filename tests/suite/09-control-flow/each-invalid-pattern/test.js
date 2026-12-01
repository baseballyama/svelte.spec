import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.pattern"],
	description: "The context must be an identifier or a destructuring pattern: expected_pattern",
	kind: 'compile-error',
	error: { code: 'expected_pattern' }
});
