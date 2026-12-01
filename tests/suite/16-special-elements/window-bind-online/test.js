import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.online'],
	description: 'bind:online reads navigator.onLine on instantiation and after online and offline events',
	kind: 'runtime',
	html: '<output>true</output>',
	ssrHtml: '<output>unknown</output>',
	test({ target, window, flushSync, assert }) {
		const output = target.querySelector('output');
		Object.defineProperty(window.navigator, 'onLine', { value: false, configurable: true });
		try {
			window.dispatchEvent(new window.Event('offline'));
			flushSync();
			assert.equal(output.textContent, 'false');
			Object.defineProperty(window.navigator, 'onLine', { value: true, configurable: true });
			window.dispatchEvent(new window.Event('online'));
			flushSync();
			assert.equal(output.textContent, 'true');
		} finally {
			delete window.navigator.onLine;
		}
	}
});
