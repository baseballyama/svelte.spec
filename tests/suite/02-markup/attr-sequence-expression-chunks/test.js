import { defineTest } from '#harness';

export default defineTest({
	spec: ["attr.sequence-expression"],
	description: "A sequence expression in a chunk of a value with several chunks is not rejected",
	kind: 'compile',
	compileOptions: { runes: true },
	warnings: []
});
