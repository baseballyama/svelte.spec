import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props', 'legacy.let.named-slot'],
	description: 'The name attribute of a slot element is not a slot prop; let: on an element with a slot attribute receives the props of that slot',
	kind: 'runtime',
	html: '<p slot="x">1 undefined</p>'
});
