import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.directive.invalid', 'component.attr.sequence-expression'],
	description: 'Near miss: attributes, spreads, bind: directives, attachments, parenthesized sequence expressions and custom properties are allowed on components',
	kind: 'compile',
	warnings: []
});
