import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.boundary-const-reference'],
	description:
		'On the server, where a pending snippet is rendered in place of the content, it can read a const tag and a declaration tag of the boundary content (server only: without experimental.async, the client does not render the snippet)',
	kind: 'ssr',
	html: '<i>2</i><i>3</i>'
});
