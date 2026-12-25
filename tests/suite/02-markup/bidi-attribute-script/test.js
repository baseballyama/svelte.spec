import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi'],
	description: 'The attributes of a top-level script element are not checked for bidirectional control characters',
	kind: 'compile-warning',
	compileOptions: { runes: true },
	warnings: ['script_unknown_attribute']
});
