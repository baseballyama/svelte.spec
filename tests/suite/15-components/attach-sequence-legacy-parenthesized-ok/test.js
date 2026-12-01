import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression.attach'],
	description: 'Near miss: a parenthesized sequence expression in an attachment on a component, and an unparenthesized one on a regular element, are allowed in legacy mode',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
