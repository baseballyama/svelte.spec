import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-head.client.destroy', 'svelte-head.client.insert'],
	description: 'In legacy mode, switching the component rendered by svelte:component removes the head content of the old one and inserts that of the new one',
	kind: 'runtime',
	html: 'A <button>switch</button>',
	head: '<meta name="spec-description" content="A">',
	test({ target, document, flushSync, assert }) {
		const metas = () => [...document.head.querySelectorAll('meta[name="spec-description"]')].map((m) => m.content);
		assert.deepEqual(metas(), ['A']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(metas(), ['B']);
		target.querySelector('button').click();
		flushSync();
		assert.deepEqual(metas(), ['A']);
	}
});
