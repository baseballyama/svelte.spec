import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The first segment of a component name and the name of a shorthand style: directive are references resolved through template scopes',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>B</p><p>A</p><p style="color: blue;">outer</p><p style="color: red;">inner</p>'
});
