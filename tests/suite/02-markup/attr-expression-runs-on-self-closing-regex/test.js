import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.expression-runs-on'],
	description: 'A regular expression literal that begins with the /> of a tag and is not well-formed gives expected_token in an attribute value',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
