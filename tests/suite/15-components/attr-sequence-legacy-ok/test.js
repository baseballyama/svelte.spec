import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.attr.sequence-expression'],
	description: 'Near miss: in legacy mode, sequence expressions and multi-chunk unquoted values are allowed on components',
	kind: 'compile',
	warnings: []
});
