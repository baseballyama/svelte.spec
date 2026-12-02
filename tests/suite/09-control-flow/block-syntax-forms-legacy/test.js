import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.syntax', 'each.syntax', 'await.syntax', 'key.syntax', 'if.opening-whitespace', 'await.opening-whitespace', 'key.opening-whitespace'],
	description: 'In legacy mode, every form of the if, each, await and key blocks is accepted, including white space after the opening brace of if, await and key tags',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
