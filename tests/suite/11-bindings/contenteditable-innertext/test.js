import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.content.set', 'bind.content.input-event', 'bind.server.content'],
	description: 'bind:innerText sets and reads innerText; the server renders it escaped (no hydrate mode: jsdom lacks innerText, so setup.js approximates it once per module graph and the client test removes it afterwards)',
	kind: 'runtime',
	modes: ['client', 'server'],
	ssrHtml: '<div contenteditable>a &lt; b</div><output>a &lt; b</output>',

	test({ target, assert, flushSync }) {
		try {
			const [div] = target.querySelectorAll('div');
			const [output] = target.querySelectorAll('output');
			assert.equal(div.textContent, 'a < b');
			div.textContent = 'c';
			div.dispatchEvent(new window.Event('input'));
			flushSync();
			assert.equal(output.textContent, 'c');
		} finally {
			delete window.HTMLElement.prototype.innerText;
		}
	}
});
