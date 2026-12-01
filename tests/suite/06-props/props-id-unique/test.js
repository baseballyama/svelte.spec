import { defineTest } from '#harness';

export default defineTest({
	spec: ['props.id.string', 'props.id.unique', 'props.id.hydration', 'props.id.client-distinct', 'props.id.server-unique'],
	description: 'Each instance gets a distinct string id; hydration reuses the server ids; instances created later get ids distinct from all of them',
	kind: 'runtime',

	test({ target, assert, flushSync, logs }) {
		const ids = () => [
			target.querySelector('p').id,
			...[...target.querySelectorAll('input')].map((input) => input.id.replace(/-input$/, ''))
		];

		// the attributes rendered (on the server in hydrate mode) match the ids seen by the scripts
		assert.deepEqual(ids(), logs);
		assert.equal(new Set(logs).size, 3);
		for (const label of target.querySelectorAll('label')) {
			assert.equal(label.htmlFor, label.nextElementSibling.id);
		}

		target.querySelector('button').click();
		flushSync();
		assert.equal(logs.length, 4);
		assert.equal(new Set(logs).size, 4);
		assert.deepEqual(ids(), logs);
	},

	testServer({ assert, html, logs }) {
		assert.equal(logs.length, 3);
		assert.equal(new Set(logs).size, 3);
		for (const id of logs) assert.equal(typeof id, 'string');
		assert.ok(html.includes(`<p id="${logs[0]}">string</p>`));
	}
});
