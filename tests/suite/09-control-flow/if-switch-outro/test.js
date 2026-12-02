import { defineTest } from '#harness';

export default defineTest({
	spec: ['if.update.switch'],
	description: 'When the selected branch changes, the content of the new branch is created while the old content stays in the DOM until its outro transition has finished',
	kind: 'runtime',
	html: '<button>toggle</button><div><p>a</p></div>',

	test({ target, assert, flushSync, raf }) {
		const [button] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const a = div.querySelector('p');

		button.click();
		flushSync();
		raf.tick(50);
		const texts = [...div.querySelectorAll('p')].map((p) => p.textContent).sort();
		assert.deepEqual(texts, ['a', 'b']);
		assert.equal(a.isConnected, true);

		raf.tick(150);
		assert.equal(a.isConnected, false);
		assert.htmlEqual(div.innerHTML, '<p>b</p>');
	}
});
