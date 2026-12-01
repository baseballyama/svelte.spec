import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag', 'await.pattern'],
	description: 'The end of input inside an unclosed destructuring error pattern is unexpected_eof',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
