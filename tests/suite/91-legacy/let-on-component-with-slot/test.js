import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot.attribute-component', 'legacy.let.slotted-component'],
	description: 'A component with a slot attribute is slot content; its let: directives are in scope in its own attributes',
	kind: 'runtime',
	html: '<span>v</span>'
});
