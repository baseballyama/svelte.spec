import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.invalid-name"],
	description: "Rune names are checked in Svelte modules too",
	kind: 'compile-error',
	error: { code: 'rune_invalid_name' }
});
