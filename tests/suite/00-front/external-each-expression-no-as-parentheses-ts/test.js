import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.each-expression.no-as-parentheses', 'notation.external.each-expression.ts-as'],
	description:
		'A TypeScript as in parentheses around the whole collection is taken for the as of the each block, which leaves the closing parenthesis',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
