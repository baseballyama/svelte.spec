import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.unexpected-eof'],
	description: 'The source text ends directly after the </ of an end tag',
	kind: 'compile-error',
	error: { code: 'unexpected_eof' }
});
