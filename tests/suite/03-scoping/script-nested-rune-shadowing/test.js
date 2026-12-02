import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution'],
	description: 'A variable of a function body shadows a top-level binding of the same name, also when the variable is declared with a rune',
	kind: 'runtime',
	html: '<p>42 0</p>'
});
