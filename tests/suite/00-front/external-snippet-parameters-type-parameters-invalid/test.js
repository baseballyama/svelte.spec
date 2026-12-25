import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.snippet-parameters.type-parameters'],
	description: 'With lang="ts", the text between the angle brackets of a snippet signature must be a type parameter list',
	kind: 'compile-error',
	compileOptions: { runes: true },
	error: { code: 'js_parse_error' }
});
