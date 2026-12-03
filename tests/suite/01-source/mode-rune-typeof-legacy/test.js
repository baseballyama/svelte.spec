import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference', 'mode.option-false'],
	description: 'Near miss of mode-rune-typeof: with runes: false the same source is in legacy mode and compiles',
	kind: 'compile',
	compileOptions: { customElement: true, runes: false }
});
