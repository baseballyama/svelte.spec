import { defineTest } from '#harness';

export default defineTest({
	spec: ['state.rune.invalid-usage'],
	description:
		'In a component made legacy by the compile option runes: false (no <svelte:options>), $state(0) in the module script is rejected with rune_invalid_usage',
	kind: 'compile-error',
	compileOptions: { runes: false },
	error: { code: 'rune_invalid_usage' }
});
