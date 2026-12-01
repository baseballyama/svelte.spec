import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'Each string literal containing a bidirectional control character warns (expected to fail on the reference, whose stateful regular expression misses the second one)',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['bidirectional_control_characters', 'bidirectional_control_characters']
});
