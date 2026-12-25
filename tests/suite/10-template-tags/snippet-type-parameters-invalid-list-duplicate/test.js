import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.parameters-invalid'],
	description: 'An invalid parameter list after valid type parameters is rejected with js_parse_error: a duplicate name (expected failure: the reference throws an error without a code)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
