import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.scroll-event', 'svelte-window.bind.scroll-initial'],
	description: 'In legacy mode, bind:scrollY can bind a store value; the store is set to window.scrollY initially and after scroll events',
	kind: 'runtime',
	html: '<output>0 0</output>',
	ssrHtml: '<output>7 49</output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		const saved = Object.getOwnPropertyDescriptor(window, 'scrollY');
		try {
			Object.defineProperty(window, 'scrollY', { value: 12, configurable: true });
			window.dispatchEvent(new window.Event('scroll'));
			flushSync();
			assert.equal(output.textContent, '12 144');
		} finally {
			if (saved) Object.defineProperty(window, 'scrollY', saved);
			else delete window.scrollY;
		}
	}
});
