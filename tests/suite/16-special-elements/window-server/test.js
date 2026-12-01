import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.server', 'svelte-window.hydrate'],
	description: 'Server rendering outputs nothing for svelte:window and does not evaluate its attributes; hydration then binds',
	kind: 'runtime',
	ssrHtml: '<p>5</p>',
	testServer({ logs, assert }) {
		assert.deepEqual(logs, []);
	},
	test({ target, window, assert }) {
		assert.equal(target.querySelector('p').textContent, String(window.innerWidth));
	}
});
