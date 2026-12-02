import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.placement.const-tag"],
	description: "$state.raw as the initializer of a {@const} tag is rejected (port of validator/const-tag-invalid-rune-usage, with $state.raw)",
	kind: 'compile-error',
	error: { code: 'state_invalid_placement' }
});
