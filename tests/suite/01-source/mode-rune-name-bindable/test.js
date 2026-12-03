import { defineTest } from '#harness';

export default defineTest({
	spec: ['mode.rune-reference'],
	description: 'A reference to $bindable selects runes mode, so export let is rejected',
	kind: 'compile-error',
	error: { code: 'legacy_export_invalid' }
});
