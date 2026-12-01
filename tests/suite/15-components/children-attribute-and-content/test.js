import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-attribute'],
	description: 'When a component element has an attribute named children, that attribute is the children prop and the content is not passed as children',
	kind: 'runtime',
	html: '<div>function<i>attribute</i><i>attribute</i></div>'
});
