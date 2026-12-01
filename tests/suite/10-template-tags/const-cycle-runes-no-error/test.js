import { defineTest } from '#harness';

export default defineTest({
	spec: ["const.cycle"],
	description: "In runes mode the cycle check does not apply at compile time",
	kind: "compile",
	compileOptions: {"runes":true},
	warnings: []
});
