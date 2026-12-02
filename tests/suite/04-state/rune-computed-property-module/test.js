import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.computed-property"],
	description: "A computed member access on a rune name is rejected in a Svelte module (svelte compiler-errors sample family)",
	kind: 'compile-error',
	error: { code: 'rune_invalid_computed_property' }
});
