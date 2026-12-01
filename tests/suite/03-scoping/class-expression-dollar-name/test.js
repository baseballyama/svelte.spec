import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.dollar.unchecked","scope.class-expression"],
	description: "The name of a class expression is not checked, may start with $, and is not a store subscription (proposed expected failure: the reference rewrites the class name and emits code that fails to load)",
	kind: 'runtime',
	compileOptions: {runes: true},
	html: "<p>c</p>"
});
