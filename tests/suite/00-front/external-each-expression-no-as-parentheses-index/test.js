import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.each-expression.no-as-parentheses'],
	description:
		'Without as, parentheses around the whole collection are also rejected before an index',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
