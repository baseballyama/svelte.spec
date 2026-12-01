import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked","scope.class-expression"],
	description: "The name of a class expression is not checked and may start with $",
	kind: 'compile',
	compileOptions: { runes: true },
});
