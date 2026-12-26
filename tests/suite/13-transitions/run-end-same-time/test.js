import { defineTest } from '#harness';

export default defineTest({
	spec: ['transition.outro.wait'],
	description: 'When the animations of two runs end at the same time, the run whose animation was created first finishes first, although it was requested later ([[ref:sec-runtransition]])',
	kind: 'runtime',

	test({ target, assert, flushSync, raf, logs }) {
		const [hide] = target.querySelectorAll('button');
		hide.click();
		flushSync();
		raf.tick(20);
		raf.tick(50);
		assert.deepEqual(logs, ['outrostart long', 'outrostart delayed']);
		logs.length = 0;
		raf.tick(100);
		assert.deepEqual(logs, ['outroend long', 'outroend delayed']);
		assert.equal(target.querySelectorAll('p').length, 0);
	}
});
