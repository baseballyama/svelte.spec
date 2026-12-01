import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.lang"],
	description: "An unquoted lang=ts enables TypeScript",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
