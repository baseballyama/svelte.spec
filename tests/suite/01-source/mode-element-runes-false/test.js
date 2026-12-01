import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.option-false"],
	description: "<svelte:options runes={false} /> forces legacy mode",
	kind: 'compile',
});
