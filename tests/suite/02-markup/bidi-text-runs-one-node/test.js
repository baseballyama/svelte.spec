import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi'],
	description: 'Two runs of bidirectional control characters separated by another code point in one text node give one warning each',
	kind: 'compile-warning',
	warnings: ['bidirectional_control_characters', 'bidirectional_control_characters']
});
