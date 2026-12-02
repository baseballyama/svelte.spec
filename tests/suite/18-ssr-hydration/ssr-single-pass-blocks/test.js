import { defineTest } from '#harness';

export default defineTest({
	spec: ['ssr.single-pass', 'key.server.no-evaluation'],
	description: 'Server rendering evaluates attribute values, expression tags, the conditions of if blocks, the expressions of each blocks and the contents of each and key blocks exactly once each (the key expression is not evaluated, key.server.no-evaluation), in document order, and never evaluates the branch that is not rendered',
	kind: 'ssr',
	html: '<div title="attr">text</div> <p>if-body</p> <i>item 1</i><i>item 2</i> <b>key-body</b> <span>last</span>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, ['attr', 'text', 'if', 'if-body', 'each', 'item 1', 'item 2', 'key-body', 'last']);
	}
});
