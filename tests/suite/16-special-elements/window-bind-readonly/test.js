import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-window.bind.readonly'],
	description: 'Assigning to a read-only window binding changes neither window nor navigator',
	kind: 'runtime',
	ssrHtml: '<button>set</button><output>0 </output>',
	test({ target, window, flushSync, assert }) {
		const width = window.innerWidth;
		const online = window.navigator.onLine;
		target.querySelector('button').click();
		flushSync();
		assert.equal(window.innerWidth, width);
		assert.equal(window.navigator.onLine, online);
		assert.equal(target.querySelector('output').textContent, '5 maybe');
	}
});
