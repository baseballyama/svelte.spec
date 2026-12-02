import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.expression'],
	description: 'A member expression with computed keys made of arbitrary expressions, and a parenthesized object, are valid binding expressions',
	kind: 'compile',
	warnings: []
});
