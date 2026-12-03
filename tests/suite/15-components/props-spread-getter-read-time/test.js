import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.spread'],
	description: 'A spread layer contributes the properties of the object as they are when the prop is first read (the read-time sentence of component.props.spread): an accessor property of the spread object is read when the child reads the prop, not when the props object is created',
	kind: 'runtime',
	html: '<p>n=1</p>'
});
