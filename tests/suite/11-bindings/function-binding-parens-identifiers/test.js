import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.parens'],
	description: 'Parentheses around any sequence expression in a binding are rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_parens' }
});
