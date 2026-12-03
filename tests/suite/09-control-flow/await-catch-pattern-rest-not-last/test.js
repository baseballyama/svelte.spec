import { defineTest } from '#harness';

export default defineTest({
	spec: ['await.pattern'],
	description: 'An error pattern with a rest element that is not last is not a valid destructuring pattern: js_parse_error',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
