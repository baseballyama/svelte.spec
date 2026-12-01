import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.rune.computed-property"],
	description: "A computed member access on a rune is rejected",
	kind: 'compile-error',
	error: { code: 'rune_invalid_computed_property' }
});
