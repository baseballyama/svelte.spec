import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.runes-list"],
	description: "In runes mode codes are separated by commas",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
