import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pattern'],
	description: 'An array value pattern whose element is a literal is not a valid destructuring pattern: js_parse_error',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
