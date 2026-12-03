import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi-js'],
	description: 'A string literal of the module script containing a bidirectional control character is reported',
	kind: 'compile-warning',
	warnings: ['bidirectional_control_characters']
});
