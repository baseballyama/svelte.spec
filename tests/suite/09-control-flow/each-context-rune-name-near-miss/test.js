import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.context-rune-name'],
	description: 'A rune name other than $state or $derived as the context, and $state or $derived inside a destructuring pattern or as the index, are accepted',
	kind: 'compile',
	warnings: []
});
