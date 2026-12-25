import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-preserve-whitespace', 'component.props.children-absent'],
	description: 'Inside a pre element, at any depth, white space content of a component element is passed as the children prop; no content or a comment is not',
	kind: 'runtime',
	html: '<pre><i>true</i><b><i>true</i></b><i>false</i><i>false</i></pre><i>false</i>'
});
