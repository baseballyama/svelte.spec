import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.name.dotted'],
	description: 'A dotted name made of lowercase identifiers refers to a property of a local object',
	kind: 'runtime',
	html: '<p>a</p><p>a</p>'
});
