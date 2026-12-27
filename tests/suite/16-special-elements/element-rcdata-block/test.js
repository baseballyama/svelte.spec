import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.rcdata', 'svelte-element.hydrate'],
	description: 'The text of a svelte:element whose tag is title or textarea is that of the blocks in it, also after server rendering and hydration: nothing that the implementation adds for hydration becomes text',
	kind: 'runtime',
	test({ target, assert }) {
		assert.deepEqual([...target.children].map((e) => e.textContent), ['a', 'bc']);
	},
	testServer({ html, assert }) {
		const doc = new globalThis.window.DOMParser().parseFromString('<!doctype html><body><p></p>' + html, 'text/html');
		assert.deepEqual([...doc.body.children].slice(1).map((e) => e.textContent), ['a', 'bc']);
	}
});
