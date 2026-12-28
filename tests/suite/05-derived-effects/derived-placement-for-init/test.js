import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.valid'],
	description:
		'A derived declared in the head of a for statement is read as a derived',
	kind: 'runtime',
	html: '<p>2,2</p>'
});
