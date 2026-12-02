import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.unique', 'props.id.hydration', 'props.id.server-unique', 'props.id.string'],
	description: 'A component rendered inside svelte:head gets its own id, distinct from the others, and hydration recovers the server values (adapted from server-side-rendering/head-component-props-id)',
	kind: 'runtime',

	test({ target, assert, logs, window }) {
		const meta = window.document.head.querySelector('meta[name="id"]');
		assert.equal(logs.length, 2);
		assert.notEqual(logs[0], logs[1]);
		assert.equal(target.querySelector('p').textContent, logs[0]);
		assert.equal(meta.getAttribute('content'), logs[1]);
	},

	testServer({ assert, logs, head, html }) {
		assert.equal(logs.length, 2);
		assert.notEqual(logs[0], logs[1]);
		assert.ok(head.includes(`content="${logs[1]}"`));
		assert.ok(html.includes(`<p>${logs[0]}</p>`));
	}
});
