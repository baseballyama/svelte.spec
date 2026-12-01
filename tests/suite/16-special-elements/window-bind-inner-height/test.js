import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.inner-height'],
	description: 'bind:innerHeight reads window.innerHeight on instantiation and after resize events',
	kind: 'runtime',
	ssrHtml: '<output>-1</output>',
	test({ target, window, flushSync, assert }) {
		const [output] = target.querySelectorAll('output');
		const original = window.innerHeight;
		assert.equal(output.textContent, String(original));
		try {
			window.innerHeight = 321;
			assert.equal(output.textContent, String(original));
			window.dispatchEvent(new window.Event('resize'));
			flushSync();
			assert.equal(output.textContent, '321');
		} finally {
			window.innerHeight = original;
		}
	}
});
