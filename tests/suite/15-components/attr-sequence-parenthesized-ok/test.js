import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression', 'component.attr.sequence-expression.attach'],
	description: 'In runes mode, a parenthesized sequence expression is allowed in an attribute value (quoted or not) and in an attach tag of a component element',
	kind: 'compile'
});
