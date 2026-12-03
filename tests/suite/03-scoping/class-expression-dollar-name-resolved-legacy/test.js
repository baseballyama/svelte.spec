import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.dollar.class-expression', 'scope.class-expression'],
	description: 'Near miss: in a component, a class expression named $C is accepted when $C resolves to a binding of the enclosing scope (a let in a function body, legacy mode); inside the body the name denotes the class',
	kind: 'runtime',
	warnings: [],
	html: '<p>$C true 1</p>'
});
