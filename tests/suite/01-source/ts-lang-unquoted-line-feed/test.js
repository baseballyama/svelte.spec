import { defineTest } from '#harness';

export default defineTest({
	spec: ['source.ts.lang-attribute'],
	description: 'An unquoted lang=ts followed by a line feed does not set [TS]: the value that R captures contains the line feed',
	kind: 'compile-error',
	error: { code: 'js_parse_error' }
});
