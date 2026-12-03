import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference'],
	description: 'A reference to $host selects runes mode, so export let is rejected (compiled as a custom element)',
	kind: 'compile-error',
	compileOptions: { customElement: true },
	error: { code: 'legacy_export_invalid' }
});
