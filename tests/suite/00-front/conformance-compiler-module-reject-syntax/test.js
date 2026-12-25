import { defineTest } from '#harness';

export default defineTest({
	spec: ['conformance.compiler.reject', 'conformance.compiler.error-code'],
	description: 'A Svelte module that is not a well-formed ECMAScript module is rejected with js_parse_error',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
