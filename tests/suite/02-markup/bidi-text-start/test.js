import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi'],
	description: 'A bidirectional control character at the very start of a text node is reported',
	kind: 'compile-warning',
	warnings: ['bidirectional_control_characters']
});
