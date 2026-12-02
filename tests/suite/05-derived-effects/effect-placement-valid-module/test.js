import { defineTest } from '#harness';

export default defineTest({
	spec: ["effect.placement"],
	description: "$effect and $effect.pre as expression statements in functions and blocks of a Svelte module, including inside other effects, are accepted",
	kind: "compile",
	warnings: []
});
