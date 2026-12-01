import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.early.parens'],
	description: 'A parenthesized getter/setter sequence is rejected',
	kind: 'compile-error',
	error: { code: 'bind_invalid_parens' }
});
