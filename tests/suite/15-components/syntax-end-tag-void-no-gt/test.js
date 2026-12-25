import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.end-tag', 'markup.error.expected-token'],
	description: 'A missing > in the end tag is reported before the name of a void element',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
