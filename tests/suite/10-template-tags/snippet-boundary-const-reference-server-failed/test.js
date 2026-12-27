import { defineTest } from '#harness';

export default defineTest({
	spec: ['snippet.props.boundary-const-reference'],
	description:
		'On the server, a failed snippet can read a const tag and a declaration tag of the boundary content (server only: snippet-boundary-const-reference and snippet-boundary-declaration-reference test the client)',
	kind: 'runtime',
	modes: ['server'],

	testServer({ module, assert }) {
		assert.htmlEqual(module.run(), '<b>2 3</b>');
	}
});
