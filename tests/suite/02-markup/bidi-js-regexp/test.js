import { defineTest } from '#harness';

export default defineTest({
	spec: ["text.warning.bidi-js"],
	description: 'A regular expression literal is not checked for bidirectional control characters',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
