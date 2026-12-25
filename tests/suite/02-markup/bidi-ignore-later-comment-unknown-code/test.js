import { defineTest } from '#harness';

export default defineTest({
	spec: ['markup.ignore.unknown-code', 'text.warning.bidi-ignore'],
	description: 'An unknown code is reported for every svelte-ignore comment before a text node with bidirectional control characters, also for one that follows a comment that lists bidirectional_control_characters',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['unknown_code']
});
