import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference'],
	description: 'No warning when the handler expression is not an identifier (member and logical expressions), or is an undeclared identifier different from the attribute name',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
