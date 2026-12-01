import { defineTest } from '#harness';

export default defineTest({
	spec: ['legacy.slot-attr.early.placement'],
	description: 'A component with a slot attribute that is not a direct child of a component is not an error; the attribute is passed as a prop',
	kind: 'runtime',
	html: '<i>c</i><div><i>c</i></div>'
});
