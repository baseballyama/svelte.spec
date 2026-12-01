import { defineTest } from '#harness';

export default defineTest({
	spec: ["css.syntax.expected-token"],
	description: "An at-rule without a block must end with a semicolon",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
