import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag', 'block.expression'],
	description: 'The end of input inside an expression that is not complete is js_parse_error',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'js_parse_error' }
});
