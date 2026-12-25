import { defineTest } from '#harness';

export default defineTest({
	spec: ['each.fallback', 'each.remove-transition'],
	description: 'An else fragment that is outroing stays until its outro has finished when the list changes again',
	kind: 'runtime',

	test({ target, assert, flushSync, raf }) {
		const [one, two] = target.querySelectorAll('button');
		one.click();
		flushSync();
		raf.tick(20);
		assert.ok(target.querySelector('#empty'));
		two.click();
		flushSync();
		assert.ok(target.querySelector('#empty'));
		raf.tick(150);
		assert.equal(target.querySelector('#empty'), null);
	}
});
