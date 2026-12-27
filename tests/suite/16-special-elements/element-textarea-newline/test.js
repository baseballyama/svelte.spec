import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.rcdata', 'svelte-element.hydrate'],
	description: 'A line feed at the start of the content of a svelte:element whose tag is textarea is kept by server rendering and hydration',
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual([...target.children].map((e) => e.textContent), ['\nfoo']);
	},
	testServer({ html, assert }) {
		const doc = new globalThis.window.DOMParser().parseFromString('<!doctype html><body><p></p>' + html, 'text/html');
		assert.deepEqual([...doc.body.children].slice(1).map((e) => e.textContent), ['\nfoo']);
	}
});
