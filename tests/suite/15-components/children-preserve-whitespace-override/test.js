import { defineTest } from '#harness';

export default defineTest({
	spec: ['component.props.children-preserve-whitespace', 'snippet.props.children-override'],
	description: 'With preserveWhitespace, white space content next to a children snippet block is passed as the children prop instead of the snippet',
	kind: 'runtime',
	html: '<p>[ ]</p>'
});
