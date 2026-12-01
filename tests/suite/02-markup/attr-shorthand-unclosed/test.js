import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.error.expected-token","attr.syntax.shorthand-invalid"],
	description: "A shorthand identifier not followed by } is rejected",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
