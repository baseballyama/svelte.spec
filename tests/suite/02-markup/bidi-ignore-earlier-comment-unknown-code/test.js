import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.unknown-code', 'text.warning.bidi-ignore'],
	description: 'An unknown code is reported for a svelte-ignore comment before one that lists bidirectional_control_characters and a text node with bidirectional control characters',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code']
});
