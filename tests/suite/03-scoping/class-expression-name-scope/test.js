import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.class-expression', 'scope.dollar.unchecked'],
	description: 'The name of a class expression is a binding inside the class body, so $C there is not a store subscription',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>function</p>'
});
