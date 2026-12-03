import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.conflict', 'snippet.props.children-explicit'],
	description: 'Character references that decode to white space next to a children snippet are not content: there is no snippet_conflict and the snippet block is the children prop',
	kind: 'runtime',
	html: '<p>[a]</p>'
});
