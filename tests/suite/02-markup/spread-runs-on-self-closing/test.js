import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.error.expression-runs-on'],
	description: 'A spread attribute without its } before /> gives js_parse_error',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
