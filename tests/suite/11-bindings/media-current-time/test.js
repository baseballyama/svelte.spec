import { defineTest } from '#harness';

export default defineTest({
	spec: ['bind.media.current-time'],
	description: 'currentTime is set from a non-NaN bound value, and read back on timeupdate and on animation frames',
	kind: 'runtime',
	modes: ['client', 'hydrate'],

	test({ target, assert, flushSync, raf }) {
		const [a, b] = target.querySelectorAll('video');
		const [button] = target.querySelectorAll('button');
		const [output] = target.querySelectorAll('output');
		assert.equal(b.currentTime, 5);
		raf.tick(16);
		assert.equal(output.textContent, '0 5');

		button.click();
		flushSync();
		assert.equal(b.currentTime, 8);

		a.currentTime = 3;
		a.dispatchEvent(new window.Event('timeupdate'));
		flushSync();
		assert.equal(output.textContent, '3 8');
	}
});
