import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag'],
	description: 'The end of input inside unclosed type parameters of a snippet block is unexpected_eof',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'unexpected_eof' }
});
