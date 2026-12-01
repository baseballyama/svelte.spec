import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pattern'],
	description: 'A value pattern in the opening tag that is a template reserved word is rejected with unexpected_reserved_word',
	kind: 'compile-error',
	error: { code: 'unexpected_reserved_word' }
});
