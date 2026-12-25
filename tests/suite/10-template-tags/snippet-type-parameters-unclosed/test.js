import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.parameters-required', 'block.eof-in-tag'],
	description: 'Type parameters of a snippet block that are not closed before the end of the source text are rejected with unexpected_eof (TypeScript component)',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
