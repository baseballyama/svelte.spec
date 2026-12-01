import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.generics"],
	description: "The generics attribute is accepted without a warning when lang=\"ts\" is absent",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
