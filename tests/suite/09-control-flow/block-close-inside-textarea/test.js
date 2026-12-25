import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.close-unexpected'],
	description: 'The content of a textarea has no block tags: a closing tag there is read as an expression tag and is js_parse_error',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'js_parse_error' }
});
