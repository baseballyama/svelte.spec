import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect and $effect.pre as expression statements, also nested in functions, blocks and other effects, compile",
	kind: 'compile',
	warnings: []
});
