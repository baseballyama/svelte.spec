import { defineTest } from '#harness';

// removes the approximation installed by setup.js, and nothing else
function removeApproximation() {
	const proto = globalThis.HTMLElement?.prototype;
	const descriptor = proto && Object.getOwnPropertyDescriptor(proto, 'innerText');
	if (descriptor?.get?.name === 'innerTextApproximation') delete proto.innerText;
}

export default defineTest({
	spec: ['bind.content.set', 'bind.content.input-event', 'bind.server.content'],
	description: 'bind:innerText sets and reads innerText; the server renders it escaped (no hydrate mode: jsdom lacks innerText, so setup.js approximates it once per module graph and the client test() and the server testServer() remove it afterwards, so it does not leak into later tests of the worker)',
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
			removeApproximation();
		}
	},

	testServer() {
		// the server module graph imports setup.js too
		removeApproximation();
	}
});
