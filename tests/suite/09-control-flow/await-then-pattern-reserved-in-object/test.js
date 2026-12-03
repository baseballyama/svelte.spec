import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pattern'],
	description: 'An object value pattern whose shorthand property is a JavaScript reserved word is not a valid destructuring pattern: js_parse_error',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
