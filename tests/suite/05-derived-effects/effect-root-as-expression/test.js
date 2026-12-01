import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect.root, $effect.tracking and $effect.pending may be used as expressions",
	kind: 'compile',
	warnings: []
});
