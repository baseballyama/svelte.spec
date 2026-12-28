import { defineTest } from '#harness';

export default defineTest({
	spec: ['derived.placement.valid'],
	description:
		'A derived declared directly in a case of a switch statement is read as a derived',
	kind: 'runtime',
	html: '<p>2</p>'
});
