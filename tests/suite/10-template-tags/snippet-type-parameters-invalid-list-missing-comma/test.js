import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.parameters-invalid'],
	description: 'An invalid parameter list after valid type parameters is rejected with js_parse_error: missing comma (expected failure: the reference accepts it)',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
