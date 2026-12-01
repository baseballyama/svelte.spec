import { defineTest } from '#harness';

export default defineTest({
	spec: ["markup.ignore.unknown-code"],
	description: "In runes mode an unknown code warns",
	kind: "compile-warning",
	compileOptions: {"runes":true},
	warnings: ["unknown_code"]
});
