import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.snippets'],
	description: 'A snippet block named children inside a component element is the children prop',
	kind: 'runtime',
	html: '<div>function<b>explicit</b><b>explicit</b></div>'
});
