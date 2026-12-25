import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.snippet-parameters.no-strings'],
	description:
		'A ( inside a string literal in snippet parameters is not counted (expected failure: the reference counts parentheses without recognizing strings)',
	kind: 'compile',
	compileOptions: { runes: true }
});
