import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.reactive.cycle', 'legacy.reactive.topological'],
	description: 'A diamond-shaped dependency graph of reactive statements is not a cycle',
	kind: 'runtime',
	html: '<p>2 3 5</p>'
});
