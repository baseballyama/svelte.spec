import { defineTest } from '#harness';

export default defineTest({
	spec: ['text.warning.bidi'],
	description: 'The attributes of a top-level style element are not checked for bidirectional control characters',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
