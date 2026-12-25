import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.unexpected-eof', 'markup.error.expected-token', 'attr.value.eof'],
	description: 'The source text ends after a complete expression of an attribute value: the missing } decides the code',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
