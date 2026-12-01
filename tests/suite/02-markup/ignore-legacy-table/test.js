import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.legacy-table","markup.ignore.legacy-list"],
	description: "In legacy mode a legacyCodes table entry suppresses the code it maps to",
	kind: 'compile',
	compileOptions: { runes: false },
	warnings: []
});
