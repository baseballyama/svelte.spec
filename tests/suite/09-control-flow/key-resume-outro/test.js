import { defineTest } from '#harness';

export default defineTest({
	spec: ['key.resume-outro'],
	description: 'When the key returns to a value whose content is still outroing, that content is kept and the newer content is removed after its outro',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [two, one] = target.querySelectorAll('button');
		const [div] = target.querySelectorAll('div');
		const first = div.querySelector('p');

		two.click();
		flushSync();
		raf.tick(10);
		const second = [...div.querySelectorAll('p')].find((p) => p !== first);
		assert.equal(second.textContent, '2');

		one.click();
		flushSync();
		raf.tick(20);
		assert.equal(first.isConnected, true);

		raf.tick(300);
		assert.equal(second.isConnected, false);
		assert.equal(first.isConnected, true);
		assert.deepEqual([...div.querySelectorAll('p')], [first]);
		assert.equal(first.textContent, '1');
	}
});
