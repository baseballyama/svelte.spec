import { defineTest } from '#harness';

export default defineTest({
	spec: ['attr.value.unquoted', 'markup.error.expected-token'],
	description: "An unquoted value ends before `'`, which cannot start an attribute name, so the start tag is a syntax error",
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
