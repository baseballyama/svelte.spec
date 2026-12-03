import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.resolution', 'scope.shadowing'],
	description: 'The first segment of a dotted component name (o in <o.C />) is a reference resolved through template scopes: an each context or snippet parameter named o shadows the instance binding',
	kind: 'runtime',
	compileOptions: { runes: true },
	html: '<p>A</p><p>B</p><p>B</p>'
});
