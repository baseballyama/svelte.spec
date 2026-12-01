import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.runes-declarations","scope.dollar.unchecked"],
	description: "Near miss: in runes mode, the name of a function expression inside a function body is not checked",
	kind: 'compile',
	compileOptions: {runes: true},
	warnings: []
});
