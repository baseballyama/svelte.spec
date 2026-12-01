import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.parens'],
	description: 'A parenthesis inside a comment before the sequence is not a parenthesized sequence',
	kind: 'compile',
	warnings: []
});
