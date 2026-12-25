import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.rune.invalid-usage', 'state.rune.shadowed'],
	description: 'The same in the module script, for a parameter named $derived',
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
