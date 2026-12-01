import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.parens'],
	description: 'A parenthesized function binding is rejected even when a comment before the sequence contains a { character (proposed expected failure: the reference stops its backward scan at the { inside the comment and accepts the directive)',
	kind: 'compile-error',
	error: { code: 'bind_invalid_parens' }
});
