import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.order'],
	description:
		'Prop names that look like numbers but are not array indices are listed by Object.keys in the order of their first occurrence',
	kind: 'runtime',
	html: '<p>id,x,01,-1,1.5,4294967295,y,00,007</p>'
});
