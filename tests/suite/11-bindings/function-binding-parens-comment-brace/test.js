import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.parens'],
	description: 'A parenthesized function binding is rejected even when a comment before the sequence contains a { character',
	kind: 'compile-error',
	error: { code: 'bind_invalid_parens' }
});
