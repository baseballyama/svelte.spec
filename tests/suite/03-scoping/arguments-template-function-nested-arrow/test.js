import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.arguments', 'scope.expr.any-expression'],
	description: 'Near miss: arguments in an arrow function inside a function expression of the template refers to that function',
	kind: 'runtime',
	html: '<p>3</p>'
});
