import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.props'],
	description: 'Spread attributes of a slot element contribute slot props',
	kind: 'runtime',
	html: '123'
});
