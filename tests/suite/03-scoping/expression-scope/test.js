import { defineTest } from '#harness';

export default defineTest({
	spec: ["scope.expr.scope","scope.resolution"],
	description: "Template expressions resolve names from the scope in which they occur, including names declared later in source order",
	kind: 'runtime',
	html: "<p title=\"a\">a!</p>"
});
