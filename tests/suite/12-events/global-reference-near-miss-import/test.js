import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'No warning when the identifier resolves to an import declaration',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
