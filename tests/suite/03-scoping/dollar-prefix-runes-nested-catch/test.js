import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked"],
	description: "Near miss: a catch parameter inside a function body is not checked, even in runes mode",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
