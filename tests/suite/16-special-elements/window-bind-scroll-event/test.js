import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.scroll-event'],
	description: 'A scroll event updates bind:scrollX and bind:scrollY',
	kind: 'runtime',
	html: '<output>0 0</output>',
	test({ target, window, flushSync, assert }) {
		try {
			window.scrollX = 7;
			window.scrollY = 40;
			window.dispatchEvent(new window.Event('scroll'));
			flushSync();
			assert.equal(target.querySelector('output').textContent, '7 40');
		} finally {
			window.scrollX = 0;
			window.scrollY = 0;
		}
	}
});
