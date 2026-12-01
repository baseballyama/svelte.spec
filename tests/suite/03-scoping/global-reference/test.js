import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.global","scope.expr.evaluation"],
	description: "Unresolved references read properties of the global object",
	kind: 'runtime',
	html: "<output>global global 2 undefined</output>"
});
