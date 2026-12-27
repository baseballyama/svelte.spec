import { defineTest } from '#harness';

export default defineTest({
	spec: ['animate.unfix', 'animate.fix.positioned'],
	description: 'An item that is not fixed when it is removed keeps the inline styles that were set after an earlier removal, also when it is selected again',
	kind: 'runtime',
	modes: ['client'],

	test({ target, assert, flushSync }) {
		const [remove, restore] = target.querySelectorAll('button');
		const p = target.querySelector('#i1');
		remove.click();
		flushSync();
		restore.click();
		flushSync();
		p.style.position = 'absolute';
		p.style.width = '50px';
		remove.click();
		flushSync();
		assert.deepEqual([p.style.position, p.style.width], ['absolute', '50px'], 'removed');
		restore.click();
		flushSync();
		assert.deepEqual([p.style.position, p.style.width], ['absolute', '50px'], 'selected again');
	}
});
