import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.snippet-parameters.no-strings'],
	description:
		'A ) inside a string literal in snippet parameters does not end the parameter list (expected failure: the reference counts parentheses without recognizing strings)',
	kind: 'compile',
	compileOptions: { runes: true }
});
