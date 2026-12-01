import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.warn.global-reference', 'event.component.prop'],
	description: 'No warning when the identifier is declared, when it differs from the attribute name, or on components',
	kind: 'compile',
	warnings: []
});
