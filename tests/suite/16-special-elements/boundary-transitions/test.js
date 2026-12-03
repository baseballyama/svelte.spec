import { defineTest } from '#harness';

export default defineTest({
	spec: ['svelte-boundary.remove-content', 'svelte-boundary.reset', 'sec-boundaryhandleerrornow'],
	description:
		'When the boundary takes an exception, content with an out: transition is removed at once, without playing the outro; on reset, the failed snippet plays its outro and stays in the DOM until it ends, while the new content is already present',
	kind: 'runtime',
	html: '<p id="content">0</p><button id="inc">inc</button>',
	test({ target, flushSync, raf, logs, assert }) {
		target.querySelector('#inc').click();
		flushSync();
		assert.equal(target.querySelector('#content'), null, 'content removed without outro');
		assert.deepEqual(logs, ['onerror, content present: false']);
		const reset = target.querySelector('#reset');
		assert.ok(reset);

		raf.tick(10);
		reset.click();
		flushSync();
		const content = target.querySelector('#content');
		assert.ok(content, 'new content is present');
		assert.equal(content.textContent, '1');
		assert.ok(reset.isConnected, 'failed snippet stays while its outro plays');

		raf.tick(60);
		assert.equal(reset.style.opacity, '0.5');
		assert.ok(reset.isConnected);

		raf.tick(120);
		assert.equal(reset.isConnected, false);
		assert.htmlEqual(target.innerHTML, '<p id="content">1</p><button id="inc">inc</button>');
	}
});
