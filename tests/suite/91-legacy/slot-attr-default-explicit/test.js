import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.default-duplicate', 'legacy.slot.attribute'],
	description: 'slot="default" with only white space besides it fills the default slot',
	kind: 'runtime',
	html: '<div><p slot="default">x</p></div>'
});
