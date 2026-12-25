import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.parameters-required', 'block.eof-in-tag'],
	description: 'An unterminated string literal in the type parameters of a snippet block is rejected with unterminated_string_constant (TypeScript component)',
	kind: 'compile-error',
	error: { code: 'unterminated_string_constant' }
});
