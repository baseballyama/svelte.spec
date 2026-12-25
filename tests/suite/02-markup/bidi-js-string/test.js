import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'A string literal in the instance script containing a bidirectional control character warns',
	kind: 'compile-warning',
	isolate: true, // svelte 5.59.2 can miss the warning after an earlier compilation (sec-annex-f-bidi)
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters']
});
