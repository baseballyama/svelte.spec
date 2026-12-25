import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.eof-in-tag'],
	description: 'The end of input where the key expression of an each block is missing is js_parse_error',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'js_parse_error' }
});
