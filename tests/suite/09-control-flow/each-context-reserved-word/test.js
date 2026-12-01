import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.pattern'],
	description: 'A context that is a template reserved word is rejected with unexpected_reserved_word',
	kind: 'compile-error',
	error: { code: 'unexpected_reserved_word' }
});
