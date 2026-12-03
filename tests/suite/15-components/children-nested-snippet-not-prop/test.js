import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.snippets', 'component.props.children'],
	description: 'A snippet block nested inside an element of the content is part of the children content, not a prop of the component',
	kind: 'runtime',
	html: '<p>children</p><div><b>inner</b></div>'
});
