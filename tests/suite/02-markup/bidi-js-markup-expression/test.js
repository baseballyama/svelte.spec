import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'A string literal in a markup expression containing a bidirectional control character warns',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters']
});
