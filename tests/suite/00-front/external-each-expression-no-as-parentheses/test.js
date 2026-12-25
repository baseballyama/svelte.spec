import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.each-expression.no-as-parentheses'],
	description:
		'Without as, parentheses around the whole collection of an each block are rejected',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
