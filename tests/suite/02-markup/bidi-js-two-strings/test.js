import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'Each string literal containing a bidirectional control character warns (expected to fail on the reference, whose stateful regular expression misses the second one)',
	kind: 'compile-warning',
	isolate: true, // svelte 5.59.2 can miss the warning after an earlier compilation (sec-annex-f-bidi)
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters', 'bidirectional_control_characters']
});
