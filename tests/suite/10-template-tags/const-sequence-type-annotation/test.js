import { defineTest } from '#harness';

export default defineTest({
	spec: ['const.sequence', 'notation.external.pattern.type-annotation'],
	description: 'After a type annotation, the comma of an unparenthesized sequence is a syntax error of the tag',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
