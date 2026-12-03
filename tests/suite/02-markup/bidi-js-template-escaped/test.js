import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi-js'],
	description: 'A template literal element is checked by its cooked value: a \\u{...} escape sequence for a bidirectional control character is reported; the source contains no literal bidirectional control character',
	kind: 'compile-warning',
	warnings: ['bidirectional_control_characters']
});
