import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props'],
	description: 'The slot attribute of a slot element is not a slot prop, also when the slot element forwards a slot, while its other attributes are',
	kind: 'runtime',
	html: '<p>undefined 1</p><span>undefined 2</span>'
});
