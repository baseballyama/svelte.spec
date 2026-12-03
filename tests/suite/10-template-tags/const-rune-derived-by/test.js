import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.runes-in-initializer"],
	description: "A $derived.by call as a const tag initializer is rejected",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
