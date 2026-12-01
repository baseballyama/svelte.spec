import { defineTest } from '#harness';

export default defineTest({
	spec: ['notation.external.style-sheet.first-complete'],
	description: '</style inside a comment or a string does not end the style sheet',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
