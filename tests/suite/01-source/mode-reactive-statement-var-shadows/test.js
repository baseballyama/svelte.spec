import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.shadowed'],
	description: 'A reference to a variable with a rune name that a reactive statement declares does not affect the mode',
	kind: 'compile',
	warnings: []
});
