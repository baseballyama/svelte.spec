import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.children-explicit', 'snippet.props.children-whitespace'],
	description: 'A comment next to an explicit children snippet does not replace it (ported from runtime-runes/snippet-comment-sibling)',
	kind: 'runtime',
	html: 'The content'
});
