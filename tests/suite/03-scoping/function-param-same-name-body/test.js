import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.duplicate'],
	description: 'Near miss: a function declaration or var declaration in a function body may have the name of a parameter (they are in different scopes); the values follow ECMA-262',
	kind: 'runtime',
	html: '<p>function 2 3</p>'
});
