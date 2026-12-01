import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.strict"],
	description: "Template expressions are strict mode code at runtime",
	kind: 'runtime',
	html: "<p>true</p><p>ReferenceError</p>"
});
