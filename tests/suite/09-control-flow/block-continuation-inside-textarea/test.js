import { defineTest } from '#harness';

export default defineTest({
	spec: ['block.continuation-placement'],
	description: 'The content of a textarea has no block tags: a continuation tag there is read as an expression tag and is js_parse_error',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'js_parse_error' }
});
