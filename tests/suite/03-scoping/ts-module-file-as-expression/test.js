import { defineTest } from '#harness';

export default defineTest({
	spec: ['ts.module-file'],
	description: 'compileModule rejects an as expression',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
