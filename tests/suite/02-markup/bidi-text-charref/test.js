import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi'],
	description: 'The check applies to the decoded value: character references to the bidirectional control characters are reported, in text and in attribute values',
	kind: 'compile-warning',
	warnings: ['bidirectional_control_characters', 'bidirectional_control_characters']
});
