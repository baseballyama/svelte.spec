import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.conflict', 'snippet.props.children-override'],
	description: 'A text node that consists of U+00A0 does not conflict with a children snippet block, and is passed as the children prop instead of it',
	kind: 'runtime',
	html: '<p>[&nbsp;]</p>'
});
