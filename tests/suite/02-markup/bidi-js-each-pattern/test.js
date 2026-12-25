import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi-js'],
	description: 'A bidirectional control character in a default value in the context pattern of an each block warns',
	kind: 'compile-warning',
	isolate: true, // svelte 5.59.2 can miss the warning after an earlier compilation (sec-annex-f-bidi)
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters']
});
