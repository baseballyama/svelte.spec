import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.value.invalid"],
	description: "A quoted value consisting of one expression chunk is not directive_invalid_value",
	kind: 'compile',
	warnings: []
});
