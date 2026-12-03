import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-element.server.rcdata'],
	description: 'The text of a svelte:element whose tag is title or textarea is the value of its expression tag, also when it contains <, & or an end tag, on the client, after server rendering and after hydration',
	kind: 'runtime',
	test({ target, flushSync, assert }) {
		const [title, textarea] = target.children;
		assert.equal(title.textContent, 'a<b&c</title>');
		assert.equal(textarea.value, 'a<b&c</title>');
		target.querySelector('button').click();
		flushSync();
		assert.equal(title.textContent, '&lt;x>');
	},
	testServer({ html, assert }) {
		const doc = new globalThis.window.DOMParser().parseFromString('<!doctype html><body>' + html, 'text/html');
		const [title, textarea] = doc.body.children;
		assert.equal(title.textContent, 'a<b&c</title>');
		assert.equal(textarea.value, 'a<b&c</title>');
	}
});
