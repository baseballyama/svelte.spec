import { defineTest } from '#harness';

export default defineTest({
spec: ["mode.store-candidate"],
	description: "$state where a store named state is declared is a store subscription, not a rune",
	kind: 'compile',
	warnings: []
});
