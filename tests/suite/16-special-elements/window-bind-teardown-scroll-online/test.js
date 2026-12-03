import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.teardown'],
	description: 'After the component is destroyed, scroll, online and offline events no longer update bind:scrollX, bind:scrollY and bind:online',
	kind: 'runtime',
	html: '<button>hide</button><output>0 0 true</output>',
	ssrHtml: '<button>hide</button><output>-1 -1 unknown</output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		target.querySelector('button').click();
		flushSync();
		assert.equal(output.textContent, '0 0 true');
		try {
			window.scrollX = 5;
			window.scrollY = 60;
			window.dispatchEvent(new window.Event('scroll'));
			Object.defineProperty(window.navigator, 'onLine', { value: false, configurable: true });
			window.dispatchEvent(new window.Event('offline'));
			flushSync();
			assert.equal(output.textContent, '0 0 true');
			Object.defineProperty(window.navigator, 'onLine', { value: true, configurable: true });
			window.dispatchEvent(new window.Event('online'));
			flushSync();
			assert.equal(output.textContent, '0 0 true');
		} finally {
			window.scrollX = 0;
			window.scrollY = 0;
			delete window.navigator.onLine;
		}
	}
});
