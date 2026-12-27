import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.warn.referenced-locally'],
	description: 'The name in a declarator is a declaration and not a read, also when a later var declares the name again',
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
