import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-preserve-whitespace'],
	description: 'With preserveWhitespace, white space content of a component element is passed as the children prop; a component element without any content still has none',
	kind: 'runtime',
	html: '<p>children</p>a<p>none</p>b'
});
