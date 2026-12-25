import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.syntax.unclosed', 'markup.error.expected-token'],
	description: 'A source text that ends inside the end tag of a component element is expected_token, not block_unclosed',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
