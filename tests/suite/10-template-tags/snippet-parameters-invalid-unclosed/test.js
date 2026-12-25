import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.syntax.parameters-invalid', 'snippet.syntax'],
	description: 'An invalid parameter list whose closing parenthesis is missing is rejected with expected_token, not js_parse_error',
	kind: 'compile-error',
	error: { code: 'expected_token' }
});
