import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.syntax.spread', 'markup.error.expected-token'],
	description: 'A spread attribute whose expression is not followed by `}` is a syntax error',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
