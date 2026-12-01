import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'A string literal in the instance script containing a bidirectional control character warns',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters']
});
