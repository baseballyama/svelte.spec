import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.lang"],
	description: "TypeScript syntax is accepted in both the script and the template when lang=\"ts\" is used",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
