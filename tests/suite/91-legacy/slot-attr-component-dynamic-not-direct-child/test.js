import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.static', 'legacy.slot-attr.early.placement'],
	description: 'A component with a slot attribute, static or dynamic, that is not a direct child of a component element is accepted; the attribute is only a prop (ported from validator/slot-attribute-component)',
	kind: 'runtime',
	html: '<b>foo</b>a <b>dyn</b>b <b></b> <b>foo</b>c <b>dyn</b>d'
});
