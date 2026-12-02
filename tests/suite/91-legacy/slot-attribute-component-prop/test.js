import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.attribute-component'],
	description: 'A component element with a slot attribute is passed to that slot and receives slot as a prop',
	kind: 'runtime',
	html: '<div><i>x</i></div>'
});
