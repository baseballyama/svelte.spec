import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.syntax"],
	description: "as must be followed by white space",
	kind: 'compile-error',
	error: { code: 'expected_whitespace' }
});
