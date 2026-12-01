import { defineTest } from '#harness';

export default defineTest({
	spec: ["ts.erase.static"],
	description: "Identifiers in type positions are not references: no dollar reference, no arguments check",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
