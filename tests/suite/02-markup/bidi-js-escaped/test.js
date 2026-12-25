import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi-js'],
	description: 'A string literal is checked by its value: a \\u escape sequence for a bidirectional control character is reported; the source contains no literal bidirectional control character',
	kind: 'compile-warning',
	isolate: true, // svelte 5.59.2 can miss the warning after an earlier compilation (sec-annex-f-bidi)
	warnings: ['bidirectional_control_characters']
});
