import { defineTest } from '#harness';

export default defineTest({
	spec: ["each.context-rune-name"],
	description: "An each context named $derived is rejected with state_invalid_placement",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
